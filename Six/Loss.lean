module
public import Six.LossFamilies
@[expose] public section
noncomputable section
namespace Six
open Finset SimpleGraph CS

variable {n k : ℕ} {c : Fin n → Fin 2} {x y : Fin n} {s : Finset (Fin n)}

theorem loss_excluded (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (hkn : k ≤ n) :
    N n k * loss G k = ∑ s ∈ excluded G k, weight G s / Real.sqrt k := by
  have hn : 0 < N n k := by unfold N; exact_mod_cast Nat.choose_pos hkn
  have hsub : sets G k ⊆ (univ : Finset (Fin n)).powersetCard k :=
    fun s hs => mem_powersetCard.mpr ⟨subset_univ _,((mem_sets_iff G).mp hs).1⟩
  rw [loss,u,f,← sub_div,mul_div_cancel₀ _ hn.ne',score]
  rw [← sum_sdiff (f := fun s => weight G s / Real.sqrt k) hsub]
  simp only [excluded, div_eq_mul_inv, ← sum_mul,add_sub_cancel_right]

private theorem sum_const_deg (s : Finset (Fin n)) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (d : ℝ) (hd : ∀ v ∈ s, (G.degree v : ℝ) = d) :
    ∑ v ∈ s, (G.degree v : ℝ)^2 = s.card * d^2 := by
  rw [sum_congr rfl (g := fun _ => d^2) (fun v hv => congrArg (· ^ 2) (hd v hv)),
    sum_const,nsmul_eq_mul]

private theorem mono_weight (i : Fin 2) (hk : 2 ≤ k) (hs : s ∈ (sideOf c i).powersetCard k) :
    weight (multi c) s / Real.sqrt k = ((n-part c i : ℕ) : ℝ) := by
  obtain ⟨sub,hc⟩ := mem_powersetCard.mp hs
  have hk' : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  rw [weight,← Real.sqrt_div (sum_nonneg fun _ _ => sq_nonneg _),
    sum_const_deg s (multi c) ((n-part c i : ℕ) : ℝ),hc,mul_div_cancel_left₀ _ hk'.ne',
    Real.sqrt_sq (Nat.cast_nonneg _)]
  intro v hv
  rw [multi_degree,Fintype.card_fin,mem_sideOf.mp (sub hv)]

private theorem mono_sum (c : Fin n → Fin 2) (i : Fin 2) (hk : 2 ≤ k) :
    (∑ s ∈ (sideOf c i).powersetCard k, weight (multi c) s / Real.sqrt k) =
    ((n-part c i : ℕ) : ℝ) * N (part c i) k := by
  rw [sum_congr rfl (g := fun _ => ((n-part c i : ℕ) : ℝ)) (fun s hs => mono_weight i hk hs),
    sum_const,nsmul_eq_mul,card_powersetCard,card_sideOf,mul_comm]
  rfl

private theorem parts_two (c : Fin n → Fin 2) : part c 0 + part c 1 = n := by
  have h := sum_part c
  rw [show (univ : Finset (Fin 2)) = {0,1} by decide, sum_pair (by decide : (0:Fin 2) ≠ 1),
    Fintype.card_fin] at h
  exact h

theorem loss_multi (c : Fin n → Fin 2) (hk : 2 ≤ k) (hkn : k ≤ n) :
    N n k * loss (multi c) k = ((n-part c 0 : ℕ) : ℝ) * N (part c 0) k +
      (part c 0 : ℝ) * N (n-part c 0) k := by
  have h := parts_two c
  rw [loss_excluded _ hkn,excluded_multi c hk,sum_union (side_disjoint c hk),
    mono_sum c 0 hk,mono_sum c 1 hk,show n - part c 1 = part c 0 by omega,
    show part c 1 = n - part c 0 by omega]

private theorem deg_mono (v : Fin n) (hv : c v = c x) :
    (multi c).degree v = n - part c (c x) := by rw [multi_degree,Fintype.card_fin,hv]

private theorem deg_cut_endpoint (hxy : c x ≠ c y) :
    ((cut c x y).degree x : ℝ) = ((n-part c (c x) : ℕ) : ℝ) - 1 ∧
    ((cut c x y).degree y : ℝ) = ((n-part c (c y) : ℕ) : ℝ) - 1 := by
  have hd : (multi c).Adj x y := hxy
  have hx : 1 ≤ (multi c).degree x := Nat.succ_le_of_lt (card_pos.mpr ⟨_,
    (((multi c).mem_neighborFinset x y).mpr hd)⟩)
  have hy : 1 ≤ (multi c).degree y := Nat.succ_le_of_lt (card_pos.mpr ⟨_,
    (((multi c).mem_neighborFinset y x).mpr hd.symm)⟩)
  simp only [cut_degree hxy,or_true,true_or,ite_true,Nat.cast_sub hx,Nat.cast_sub hy,Nat.cast_one]
  rw [multi_degree,multi_degree,Fintype.card_fin]
  exact ⟨rfl,rfl⟩

private theorem deg_cut_rest (hxy : c x ≠ c y) (t : Finset (Fin n)) (ht : t ⊆ (sideOf c (c x)).erase x) :
    (∑ z ∈ t, ((cut c x y).degree z : ℝ)^2) =
      (t.card : ℝ) * ((n-part c (c x) : ℕ) : ℝ)^2 := by
  apply sum_const_deg
  intro z hz
  obtain ⟨hzx,hc⟩ := mem_erase.mp (ht hz)
  have he := mem_sideOf.mp hc
  have hzy : z ≠ y := ne_of_apply_ne c (he ▸ hxy)
  rw [cut_degree hxy,ite_eq_right (not_or.mpr ⟨hzx,hzy⟩),deg_mono _ he]

private theorem old_difference (hxy : c x ≠ c y) (hk : 2 ≤ k)
    (hs : s ∈ (sideOf c (c x)).powersetCard k) :
    weight (multi c) s / Real.sqrt k - weight (cut c x y) s / Real.sqrt k =
      if x ∈ s then lossDecrease (n - part c (c x) : ℕ) k else 0 := by
  have hsub := (mem_powersetCard.mp hs).1
  have hcard := (mem_powersetCard.mp hs).2
  rw [mono_weight _ hk hs,weight,← Real.sqrt_div (sum_nonneg fun _ _ => sq_nonneg _)]
  have hk' : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  split
  · next hx =>
      have hsub' : s.erase x ⊆ (sideOf c (c x)).erase x := erase_subset_erase _ hsub
      rw [← add_sum_erase _ _ hx, (deg_cut_endpoint hxy).1, deg_cut_rest hxy _ hsub',
        card_erase_of_mem hx,hcard,Nat.cast_sub (by omega : 1 ≤ k),Nat.cast_one,lossDecrease]
      congr 2
      field_simp
      ring
  · next hx =>
      have hsub' : s ⊆ (sideOf c (c x)).erase x := by
        intro z hz
        exact mem_erase.mpr ⟨fun h => hx (h ▸ hz),hsub hz⟩
      rw [deg_cut_rest hxy _ hsub',hcard,mul_div_cancel_left₀ _ hk'.ne',
        Real.sqrt_sq (Nat.cast_nonneg _),sub_self]

private theorem contains_count {U : Finset (Fin n)} (hx : x ∈ U) (hk : 2 ≤ k) :
    ((U.powersetCard k).filter (x ∈ ·)).card = (U.card-1).choose (k-1) := by
  have he : (U.powersetCard k).filter (x ∈ ·) =
      ((U.erase x).powersetCard (k-1)).image (insert x) := by
    ext s
    rw [mem_filter,mem_image,mem_powersetCard]
    constructor
    · rintro ⟨⟨hs,hc⟩,hx'⟩
      exact ⟨s.erase x,mem_powersetCard.mpr
        ⟨erase_subset_erase _ hs,by rw [card_erase_of_mem hx',hc]⟩,insert_erase hx'⟩
    · rintro ⟨t,ht,rfl⟩
      obtain ⟨sub,card⟩ := mem_powersetCard.mp ht
      have hxt : x ∉ t := fun h => notMem_erase x U (sub h)
      refine ⟨⟨insert_subset hx (sub.trans (erase_subset _ _)),?_⟩,mem_insert_self _ _⟩
      rw [card_insert_of_notMem hxt,card]
      omega
  rw [he,card_image_of_injOn,card_powersetCard,card_erase_of_mem hx]
  intro s hs t ht he
  have hxs : x ∉ s := fun h => notMem_erase x U ((mem_powersetCard.mp hs).1 h)
  have hxt : x ∉ t := fun h => notMem_erase x U ((mem_powersetCard.mp ht).1 h)
  simpa only [erase_insert hxs,erase_insert hxt] using congrArg (fun z : Finset (Fin n) => z.erase x) he

private theorem old_side (hxy : c x ≠ c y) (hk : 2 ≤ k) :
    (∑ s ∈ (sideOf c (c x)).powersetCard k,
      (weight (multi c) s / Real.sqrt k - weight (cut c x y) s / Real.sqrt k)) =
    N (part c (c x)-1) (k-1) * lossDecrease (n-part c (c x) : ℕ) k := by
  rw [sum_congr rfl (g := fun s => if x ∈ s then lossDecrease (n-part c (c x) : ℕ) k else 0)
    (fun s hs => old_difference hxy hk hs),← sum_filter,sum_const,nsmul_eq_mul,
    contains_count (mem_sideOf.mpr rfl) hk,card_sideOf]
  rfl

private theorem swap_weight (c : Fin n → Fin 2) (x y : Fin n) (s : Finset (Fin n)) :
    weight (cut c x y) s = weight (cut c y x) s := by
  apply congrArg Real.sqrt
  apply sum_congr rfl
  intro z _
  have he : (cut c x y).degree z = (cut c y x).degree z := by
    rw [← card_neighborFinset_eq_degree, ← card_neighborFinset_eq_degree]
    congr 1
    ext w
    rw [mem_neighborFinset,mem_neighborFinset,cut_swap]
  rw [he]

private theorem old_sum (hx : c x = 0) (hy : c y = 1) (hk : 2 ≤ k) :
    (∑ s ∈ excluded (multi c) k,
      (weight (multi c) s / Real.sqrt k - weight (cut c x y) s / Real.sqrt k)) =
    lossOld (part c 0) (n - part c 0) k := by
  have hxy : c x ≠ c y := by omega
  have hx' := old_side hxy hk
  have hy' := old_side hxy.symm hk
  simp only [hx] at hx'
  simp only [hy,swap_weight c y x] at hy'
  have h := parts_two c
  rw [excluded_multi c hk,sum_union (side_disjoint c hk),hx',hy',
    show n - part c 1 = part c 0 by omega,show part c 1 = n - part c 0 by omega]
  rfl

private theorem detached_side (hxy : c x ≠ c y) (hk : 2 ≤ k) :
    (∑ s ∈ detached c x y k, weight (cut c x y) s / Real.sqrt k) =
    N (part c (c x)-1) (k-2) * lossRMS (n-part c (c x) : ℕ) (n-part c (c y) : ℕ) k := by
  have hne := ne_of_apply_ne c hxy
  let T := ((sideOf c (c x)).erase x).powersetCard (k-2)
  have no : ∀ t ∈ T, x ∉ insert y t ∧ y ∉ t := by
    intro t ht
    have hs := (mem_powersetCard.mp ht).1
    exact ⟨fun h => notMem_erase x _ (hs ((mem_insert.mp h).resolve_left hne)),
      fun h => hxy (mem_sideOf.mp (mem_erase.mp (hs h)).2).symm⟩
  have inj : Set.InjOn (fun t => insert x (insert y t)) (↑T : Set (Finset (Fin n))) := by
    intro s hs t ht he
    simpa only [erase_insert (no s hs).1,erase_insert (no s hs).2,
      erase_insert (no t ht).1,erase_insert (no t ht).2] using
      congrArg (fun z : Finset (Fin n) => (z.erase x).erase y) he
  rw [detached,sum_image inj]
  rw [sum_congr rfl (g := fun _ => lossRMS (n-part c (c x) : ℕ) (n-part c (c y) : ℕ) k)
    (fun s hs => ?_),sum_const,nsmul_eq_mul,card_powersetCard,
    card_erase_of_mem (mem_sideOf.mpr rfl),card_sideOf]
  · rfl
  · obtain ⟨hsub,hc⟩ := mem_powersetCard.mp hs
    rw [weight,← Real.sqrt_div (sum_nonneg fun _ _ => sq_nonneg _),sum_insert (no s hs).1,
      sum_insert (no s hs).2,deg_cut_rest hxy s hsub,(deg_cut_endpoint hxy).1,
      (deg_cut_endpoint hxy).2,hc,Nat.cast_sub hk,Nat.cast_ofNat,lossRMS,add_assoc]

private theorem detached_sum (hx : c x = 0) (hy : c y = 1) (hk : 2 ≤ k) :
    (∑ s ∈ detached c x y k ∪ detached c y x k, weight (cut c x y) s / Real.sqrt k) =
      lossNew (part c 0) (n-part c 0) k := by
  have hxy : c x ≠ c y := by omega
  have h := parts_two c
  have hx' := detached_side hxy hk
  have hy' := detached_side hxy.symm hk
  simp only [hx,hy,show n - (n - part c 0) = part c 0 by omega,
    show part c 1 = n - part c 0 by omega] at hx'
  simp only [hx,hy,swap_weight c y x,show n - (n - part c 0) = part c 0 by omega,
    show part c 1 = n - part c 0 by omega] at hy'
  unfold lossNew
  split
  · next he =>
      subst k
      rw [← detached_equal_two hxy,union_self,hx']
      simp [N]
  · next he =>
      rw [sum_union (detached_disjoint hxy (by omega)),hx',hy']

theorem loss_cut (hx : c x = 0) (hy : c y = 1) (hk : 2 ≤ k) (hkn : k ≤ n) :
    N n k * (loss (cut c x y) k - loss (multi c) k) =
      lossNew (part c 0) (n-part c 0) k - lossOld (part c 0) (n-part c 0) k := by
  have hxy : c x ≠ c y := by omega
  have ho := old_sum hx hy hk
  rw [sum_sub_distrib] at ho
  rw [mul_sub,loss_excluded _ hkn,loss_excluded _ hkn,excluded_cut hxy hk,
    sum_union (old_new_disjoint hxy hk),detached_sum hx hy hk,← ho]
  ring

end Six
