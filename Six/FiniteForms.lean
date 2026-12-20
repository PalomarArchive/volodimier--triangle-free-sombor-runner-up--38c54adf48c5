module
public import Six.FiniteFormsDefs
public import Six.LossShape
@[expose] public section
noncomputable section
namespace Six
open Finset SimpleGraph CS

variable {n k : ℕ}

private def pool (d : Fin n → ℕ) (s : Finset (Fin n)) (k t z : ℕ) : ℝ :=
  ∑ S ∈ s.powersetCard t,
    Real.sqrt ((↑((∑ v ∈ S, (d v)^2) + z : ℕ) : ℝ) / k)

private theorem pool_u (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (hkn : k ≤ n) :
    N n k * u G k = pool (fun v => G.degree v) univ k k 0 := by
  have hn : N n k ≠ 0 := by unfold N; exact_mod_cast (Nat.choose_pos hkn).ne'
  rw [u, mul_div_cancel₀ _ hn, pool]
  refine sum_congr rfl fun s _ => ?_
  rw [weight, Real.sqrt_div (Nat.cast_nonneg _), Nat.add_zero, Nat.cast_sum]
  simp only [Nat.cast_pow]

private theorem pool_insert (d : Fin n → ℕ) {s : Finset (Fin n)} {x : Fin n}
    (hx : x ∉ s) (k t z : ℕ) :
    pool d (insert x s) k (t+1) z =
      pool d s k (t+1) z + pool d s k t (z + (d x)^2) := by
  have hnot : ∀ S ∈ s.powersetCard t, x ∉ S :=
    fun S hS hxS => hx ((mem_powersetCard.mp hS).1 hxS)
  have hd : Disjoint (s.powersetCard (t+1)) ((s.powersetCard t).image (insert x)) := by
    refine disjoint_left.mpr ?_
    intro S hS hxS
    obtain ⟨T,_,rfl⟩ := mem_image.mp hxS
    exact hx ((mem_powersetCard.mp hS).1 (mem_insert_self _ _))
  have hi : Set.InjOn (fun S : Finset (Fin n) => insert x S) (↑(s.powersetCard t) : Set (Finset (Fin n))) := by
    intro S hS T hT he
    simpa only [erase_insert (hnot _ hS), erase_insert (hnot _ hT)] using
      congrArg (fun U : Finset (Fin n) => U.erase x) he
  unfold pool
  rw [powersetCard_succ_insert hx, sum_union hd, sum_image hi]
  refine congrArg (_ + ·) (sum_congr rfl fun S hS => ?_)
  rw [sum_insert (hnot _ hS), add_comm ((d x)^2), add_assoc, add_comm ((d x)^2)]

/-- A fixed-size set in the union of disjoint pools decomposes uniquely
into an ordered pair of subsets of the indicated sizes. -/
private theorem pool_groups (d : Fin n → ℕ) {A B : Finset (Fin n)} {l r : ℕ}
    (hab : Disjoint A B) (hl : ∀ x ∈ A, d x = l) (hr : ∀ x ∈ B, d x = r)
    (k t z : ℕ) :
    pool d (A ∪ B) k t z = groups A.card B.card l r t z k := by
  have hi : ∀ S ∈ (A ∪ B).powersetCard t, (S ∩ A).card ∈ range (t+1) := by
    intro S hS
    rw [mem_range, ← (mem_powersetCard.mp hS).2]
    exact Nat.lt_succ_of_le (card_le_card inter_subset_left)
  unfold pool groups
  rw [← sum_fiberwise_of_maps_to (g := fun S => (S ∩ A).card) hi]
  refine sum_congr rfl fun i hti => ?_
  have hi' := Nat.le_of_lt_succ (mem_range.mp hti)
  have hrs (U V : Finset (Fin n)) (hU : U ⊆ A) (hV : V ⊆ B) :
      (U ∪ V) ∩ A = U ∧ (U ∪ V) ∩ B = V := by
    constructor
    · ext v
      rw [mem_inter, mem_union]
      exact ⟨fun h => h.1.resolve_right (fun hv => disjoint_left.mp hab h.2 (hV hv)),
        fun hv => ⟨Or.inl hv, hU hv⟩⟩
    · ext v
      rw [mem_inter, mem_union]
      exact ⟨fun h => h.1.resolve_left (fun hv => disjoint_left.mp hab (hU hv) h.2),
        fun hv => ⟨Or.inr hv, hV hv⟩⟩
  let R : ℝ := Real.sqrt ((↑(i*l^2 + (t-i)*r^2 + z : ℕ) : ℝ) / k)
  have hc : (∑ _p ∈ (A.powersetCard i) ×ˢ (B.powersetCard (t-i)), R) =
      ↑(A.card.choose i * B.card.choose (t-i) : ℕ) * R := by
    rw [sum_const, nsmul_eq_mul, card_product, card_powersetCard, card_powersetCard]
  refine Eq.trans ?_ hc
  refine sum_bij' (fun S _ => (S ∩ A, S ∩ B)) (fun p _ => p.1 ∪ p.2)
    ?_ ?_ ?_ ?_ ?_
  · intro S hS
    obtain ⟨hS,hA⟩ := mem_filter.mp hS
    obtain ⟨hs,hcard⟩ := mem_powersetCard.mp hS
    have hu : S ∩ A ∪ S ∩ B = S := by rw [← inter_union_distrib_left, inter_eq_left.mpr hs]
    have hsum := card_union_of_disjoint
      (hab.mono (show S ∩ A ⊆ A from inter_subset_right)
        (show S ∩ B ⊆ B from inter_subset_right))
    rw [hu,hcard,hA] at hsum
    exact mem_product.mpr ⟨mem_powersetCard.mpr ⟨inter_subset_right, hA⟩,
      mem_powersetCard.mpr ⟨inter_subset_right, by change (S ∩ B).card = _; omega⟩⟩
  · intro p hp
    obtain ⟨hU,hV⟩ := mem_product.mp hp
    obtain ⟨hu,hu'⟩ := mem_powersetCard.mp hU
    obtain ⟨hv,hv'⟩ := mem_powersetCard.mp hV
    refine mem_filter.mpr ⟨mem_powersetCard.mpr ⟨union_subset_union hu hv, ?_⟩, ?_⟩
    · rw [card_union_of_disjoint (hab.mono hu hv), hu', hv', Nat.add_sub_of_le hi']
    · exact congrArg card (hrs _ _ hu hv).1 |>.trans hu'
  · intro S hS
    exact (inter_union_distrib_left S A B).symm.trans
      (inter_eq_left.mpr (mem_powersetCard.mp (mem_filter.mp hS).1).1)
  · intro p hp
    obtain ⟨hU,hV⟩ := mem_product.mp hp
    have he := hrs _ _ (mem_powersetCard.mp hU).1 (mem_powersetCard.mp hV).1
    exact Prod.ext he.1 he.2
  · intro S hS
    obtain ⟨hS,hA⟩ := mem_filter.mp hS
    obtain ⟨hs,hcard⟩ := mem_powersetCard.mp hS
    have hu : S ∩ A ∪ S ∩ B = S := by rw [← inter_union_distrib_left, inter_eq_left.mpr hs]
    have hd := hab.mono (show S ∩ A ⊆ A from inter_subset_right)
        (show S ∩ B ⊆ B from inter_subset_right)
    have hsum := card_union_of_disjoint hd
    rw [hu,hcard,hA] at hsum
    have hb : (S ∩ B).card = t-i := by omega
    have he : (∑ v ∈ S, (d v)^2) = i*l^2 + (t-i)*r^2 := by
      conv_lhs => rw [← hu, sum_union hd]
      rw [sum_const_nat (fun v hv => congrArg (· ^ 2) (hl v (mem_inter.mp hv).2)),
          sum_const_nat (fun v hv => congrArg (· ^ 2) (hr v (mem_inter.mp hv).2)), hA, hb]
    rw [he]

private def side (c : Fin n → Fin 2) (i : Fin 2) : Finset (Fin n) :=
  univ.filter (fun v => c v = i)

private theorem side_mem {c : Fin n → Fin 2} {i : Fin 2} {v : Fin n} :
    v ∈ side c i ↔ c v = i := by simp [side]

private theorem side_union (c : Fin n → Fin 2) : side c 0 ∪ side c 1 = univ := by
  ext v
  rw [mem_union, side_mem, side_mem, iff_true_intro (mem_univ v), iff_true]
  omega

private theorem side_disjoint (c : Fin n → Fin 2) : Disjoint (side c 0) (side c 1) := by
  refine disjoint_left.mpr ?_
  intro v hv hv'
  have := side_mem.mp hv
  have := side_mem.mp hv'
  omega

private theorem side_count (c : Fin n → Fin 2) :
    (side c 1).card = n - part c 0 := by
  have h := card_union_of_disjoint (side_disjoint c)
  rw [side_union, card_univ, Fintype.card_fin] at h
  change _ = n - (side c 0).card
  omega

private theorem side_degree_left {c : Fin n → Fin 2} {v : Fin n} (hv : v ∈ side c 0) :
    (multi c).degree v = n - part c 0 := by
  rw [multi_degree, Fintype.card_fin, side_mem.mp hv]

private theorem side_degree_right {c : Fin n → Fin 2} {v : Fin n} (hv : v ∈ side c 1) :
    (multi c).degree v = part c 0 := by
  rw [multi_degree, Fintype.card_fin, side_mem.mp hv]
  have h := card_union_of_disjoint (side_disjoint c)
  rw [side_union, card_univ, Fintype.card_fin] at h
  change n - (side c 1).card = (side c 0).card
  omega

/-- All subsets, regardless of connectivity, for a complete bipartite graph. -/
theorem u_multi (c : Fin n → Fin 2) (_hk : 2 ≤ k) (hkn : k ≤ n) :
    N n k * u (multi c) k = fullU (part c 0) (n - part c 0) k := by
  rw [pool_u _ hkn, ← side_union c, pool_groups _ (side_disjoint c)
    (fun _ hv => side_degree_left hv) (fun _ hv => side_degree_right hv), side_count]
  rfl

private theorem pool_two (d : Fin n → ℕ) {s : Finset (Fin n)} {x y : Fin n}
    (hx : x ∉ insert y s) (hy : y ∉ s) (hk : 2 ≤ k) :
    pool d (insert x (insert y s)) k k 0 =
      pool d s k k 0 + pool d s k (k-1) ((d y)^2) + pool d s k (k-1) ((d x)^2) +
      pool d s k (k-2) ((d x)^2 + (d y)^2) := by
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hk
  rw [Nat.add_comm 2, pool_insert d hx, pool_insert d hy, pool_insert d hy]
  simp only [zero_add, Nat.add_sub_cancel, add_assoc]
  rfl

/-- All subsets after deleting one cross-edge, regardless of connectivity. -/
theorem u_cut {c : Fin n → Fin 2} {x y : Fin n} (hx : c x = 0) (hy : c y = 1)
    (hk : 2 ≤ k) (hkn : k ≤ n) :
    N n k * u (cut c x y) k = cutU (part c 0) (n - part c 0) k := by
  have hxy : c x ≠ c y := by rw [hx, hy]; decide
  have hx0 := side_mem.mpr hx
  have hy1 := side_mem.mpr hy
  let A := (side c 0).erase x
  let B := (side c 1).erase y
  have hd : Disjoint A B := (side_disjoint c).mono (erase_subset x _) (erase_subset y _)
  have he : insert x (insert y (A ∪ B)) = univ := by
    rw [← union_insert, ← insert_union, show insert x A = _ from insert_erase hx0,
      show insert y B = _ from insert_erase hy1, side_union]
  have hx' : x ∉ insert y (A ∪ B) := by
    simp [A,B,side_mem,hx,ne_of_apply_ne c hxy]
  have hy' : y ∉ A ∪ B := by
    simp [A,B,side_mem,hy]
  have ha : A.card = part c 0 - 1 := card_erase_of_mem hx0
  have hb : B.card = n - part c 0 - 1 := (card_erase_of_mem hy1).trans
    (congrArg (· - 1) (side_count c))
  let d := fun v => (cut c x y).degree v
  have hl : ∀ v ∈ A, d v = n - part c 0 := by
    intro v hv
    have hvx := (mem_erase.mp hv).1
    have hv0 := (mem_erase.mp hv).2
    have hvy : v ≠ y := fun h => disjoint_left.mp (side_disjoint c) hv0 (h.symm ▸ hy1)
    rw [show d v = _ from cut_degree hxy v, ite_eq_right (not_or_intro hvx hvy)]
    exact side_degree_left hv0
  have hr : ∀ v ∈ B, d v = part c 0 := by
    intro v hv
    have hvy := (mem_erase.mp hv).1
    have hv1 := (mem_erase.mp hv).2
    have hvx : v ≠ x := fun h => disjoint_left.mp (side_disjoint c) (h.symm ▸ hx0) hv1
    rw [show d v = _ from cut_degree hxy v, ite_eq_right (not_or_intro hvx hvy)]
    exact side_degree_right hv1
  have dx : d x = n - part c 0 - 1 := by
    rw [show d x = _ from cut_degree hxy x, ite_eq_left (Or.inl rfl), side_degree_left hx0]
  have dy : d y = part c 0 - 1 := by
    rw [show d y = _ from cut_degree hxy y, ite_eq_left (Or.inr rfl), side_degree_right hy1]
  rw [pool_u _ hkn, ← he, pool_two d hx' hy' hk, dx, dy]
  have H (t z : ℕ) := pool_groups d hd hl hr k t z
  simp only [H, ha, hb, cutU]

end Six
