module
public import Six.ReduceDefs

/-!
A triangle-free non-bipartite graph has at most floor((n-1)²/4)+1 edges.
Take a maximum-degree vertex z with d neighbours. Those neighbours form
an independent set U, so some edge xy lies entirely outside U. There are
at most d+1 edges within U ∪ {x,y}, and the remaining n−d−2 vertices
cover at most d edges each. This also handles disconnected graphs.
-/

@[expose] public section
noncomputable section
namespace Six
open Finset SimpleGraph CS
variable {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]

theorem outside_edge (hG : G.CliqueFree 3) (hnb : ¬ Bicol G) (z : Fin n) :
    ∃ x y, x ∉ G.neighborFinset z ∧ y ∉ G.neighborFinset z ∧ G.Adj x y := by
  by_contra! h
  apply hnb
  let c : Fin n → Fin 2 := fun v => if v ∈ G.neighborFinset z then 0 else 1
  refine ⟨c, fun x y hxy => ?_⟩
  change c x ≠ c y
  by_cases hx : x ∈ G.neighborFinset z <;> by_cases hy : y ∈ G.neighborFinset z
  · exact False.elim (G.isIndepSet_neighborSet_of_triangleFree hG z
      ((mem_neighborFinset _ _ _).mp hx) ((mem_neighborFinset _ _ _).mp hy) hxy.ne hxy)
  · simp only [c, hx, hy, ite_true, ite_false]; decide
  · simp only [c, hx, hy, ite_true, ite_false]; decide
  · exact False.elim (h x y hx hy hxy)

omit [DecidableRel G.Adj] in
theorem no_common (hG : G.CliqueFree 3) {x y : Fin n} (h : G.Adj x y)
    (w : Fin n) (hx : G.Adj x w) (hy : G.Adj y w) : False :=
  G.isIndepSet_neighborSet_of_triangleFree hG w hx.symm hy.symm h.ne h

private def count (s t : Finset (Fin n)) : ℕ := ∑ x ∈ s, (t.filter (G.Adj x)).card

private lemma count_flip (s t : Finset (Fin n)) : count G s t = count G t s := by
  simp only [count, card_filter]
  rw [sum_comm]
  exact sum_congr rfl fun y _ => sum_congr rfl fun x _ => by simp only [G.adj_comm x y]

private lemma count_add (s t : Finset (Fin n)) :
    count G s t + count G s tᶜ = count G s univ := by
  rw [count_flip G s t, count_flip G s tᶜ, count_flip G s univ]
  exact sum_add_sum_compl _ _

private lemma cover_estimate (s : Finset (Fin n)) (d : ℕ)
    (hm : ∀ v, G.degree v ≤ d) (hc : count G s s ≤ 2*d + 2) :
    G.edgeFinset.card ≤ sᶜ.card*d + d + 1 := by
  have hh : count G univ univ = 2*G.edgeFinset.card := by
    simpa only [degree, neighborFinset_eq_filter, count] using G.sum_degrees_eq_twice_card_edges
  have hb : count G sᶜ univ ≤ sᶜ.card * d := by
    calc
      _ = ∑ v ∈ sᶜ, G.degree v := by simp only [degree, neighborFinset_eq_filter, count]
      _ ≤ ∑ _v ∈ sᶜ, d := sum_le_sum fun v _ => hm v
      _ = _ := sum_const_nat (fun _ _ => rfl)
  have he : count G s univ + count G sᶜ univ = count G univ univ := sum_add_sum_compl _ _
  have hcross := count_add G s s
  rw [count_flip G s sᶜ] at hcross
  have hd := count_add G sᶜ s
  omega

private lemma internal_bound (hG : G.CliqueFree 3) {z x y : Fin n}
    (hx : x ∉ G.neighborFinset z) (hy : y ∉ G.neighborFinset z) (hxy : G.Adj x y) :
    let s := insert x (insert y (G.neighborFinset z))
    s.card = G.degree z + 2 ∧ count G s s ≤ 2*G.degree z + 2 := by
  intro s
  have hx' : x ∉ insert y (G.neighborFinset z) := by simp [hx, hxy.ne]
  have hc : s.card = G.degree z + 2 := by
    rw [show s = _ from rfl, card_insert_of_notMem hx', card_insert_of_notMem hy,
      card_neighborFinset_eq_degree]
  have hsum : (s.filter (G.Adj x)).card + (s.filter (G.Adj y)).card ≤ s.card := by
    have hd : Disjoint (s.filter (G.Adj x)) (s.filter (G.Adj y)) :=
      disjoint_left.mpr fun w hw hw' =>
        no_common G hG hxy w (mem_filter.mp hw).2 (mem_filter.mp hw').2
    rw [← card_union_of_disjoint hd]
    exact card_le_card (union_subset (filter_subset _ _) (filter_subset _ _))
  have hone (v) (hv : v ∈ G.neighborFinset z) : (s.filter (G.Adj v)).card ≤ 1 := by
    have hvz := (mem_neighborFinset _ _ _).mp hv
    have h' (w) (hw : w ∈ s.filter (G.Adj v)) : w = x ∨ w = y := by
      obtain ⟨hw, hvw⟩ := mem_filter.mp hw
      rcases mem_insert.mp hw with hxw|hw
      · exact Or.inl hxw
      rcases mem_insert.mp hw with hyw|hw
      · exact Or.inr hyw
      exact False.elim (no_common G hG hvz w ((mem_neighborFinset _ _ _).mp hw) hvw)
    refine card_le_one.mpr ?_
    intro a ha b hb
    rcases h' a ha with rfl|rfl <;> rcases h' b hb with rfl|rfl
    · rfl
    · exact False.elim (no_common G hG hxy v (mem_filter.mp ha).2.symm (mem_filter.mp hb).2.symm)
    · exact False.elim (no_common G hG hxy v (mem_filter.mp hb).2.symm (mem_filter.mp ha).2.symm)
    · rfl
  have hs : count G (G.neighborFinset z) s ≤ G.degree z := by
    calc
      _ ≤ ∑ _v ∈ G.neighborFinset z, 1 := sum_le_sum hone
      _ = _ := by simp
  refine ⟨hc, ?_⟩
  unfold count at hs ⊢
  rw [sum_insert hx', sum_insert hy]
  omega

private lemma cover_arith (d r : ℕ) (hd : r + d + 2 = n) :
    (r:ℝ)*d+d+1 ≤ edges (turanGraph n 2) - h0 n := by
  rw [red_turan_product, h0]
  have h : (r:ℝ)+d+2 = 2*((n/2:ℕ):ℝ)+(n%2:ℕ) := by
    exact_mod_cast (show r+d+2 = 2*(n/2)+n%2 by omega)
  rcases show n%2 = 0 ∨ n%2 = 1 by omega with he|he
  · rw [he, Nat.cast_zero] at h ⊢
    have hu : 0 ≤ (((n/2:ℕ):ℝ) - d) * (((n/2:ℕ):ℝ) - d - 1) := by
      rcases le_or_gt (n/2) d with h'|h'
      · have : ((n/2:ℕ):ℝ) ≤ d := by exact_mod_cast h'
        exact mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith)
      · have : (d:ℝ)+1 ≤ ((n/2:ℕ):ℝ) := by exact_mod_cast Nat.succ_le_of_lt h'
        exact mul_nonneg (by linarith) (by linarith)
    linarith only [hu, congrArg (fun x : ℝ => x * d) h]
  · rw [he, Nat.cast_one] at h ⊢
    linarith only [sq_nonneg (((n/2:ℕ):ℝ) - d), congrArg (fun x : ℝ => x * d) h]

theorem nonbip_deficit (hn : 4 ≤ n) (hG : G.CliqueFree 3) (hnb : ¬ Bicol G) :
    h0 n ≤ edges (turanGraph n 2) - edges G := by
  obtain ⟨z,_,hz⟩ := (univ : Finset (Fin n)).exists_max_image (fun v => G.degree v)
    ⟨⟨0, by omega⟩, mem_univ _⟩
  obtain ⟨x,y,hx,hy,hxy⟩ := outside_edge G hG hnb z
  let s := insert x (insert y (G.neighborFinset z))
  obtain ⟨hc,hi⟩ := internal_bound G hG hx hy hxy
  have he := cover_estimate G s (G.degree z) (fun v => hz v (mem_univ _)) hi
  have hsize : sᶜ.card + G.degree z + 2 = n := by
    change s.card = _ at hc
    have hsn := card_le_univ s
    rw [card_compl, Fintype.card_fin]
    rw [Fintype.card_fin] at hsn
    omega
  have hbd : edges G ≤ (sᶜ.card:ℝ)*G.degree z + G.degree z + 1 := by
    unfold edges
    exact_mod_cast he
  linarith only [hbd, cover_arith _ _ hsize]

private lemma nonbip_adj_sum (hG : G.CliqueFree 3) (hnb : ¬ Bicol G)
    {v w : Fin n} (h : G.Adj v w) : G.degree v + G.degree w < n := by
  have hd : Disjoint (G.neighborFinset v) (G.neighborFinset w) :=
    disjoint_left.mpr fun x hv hw =>
      no_common G hG h x ((mem_neighborFinset _ _ _).mp hv) ((mem_neighborFinset _ _ _).mp hw)
  rw [← card_neighborFinset_eq_degree, ← card_neighborFinset_eq_degree,
    ← card_union_of_disjoint hd]
  refine lt_of_le_of_ne ((card_le_univ _).trans_eq (Fintype.card_fin _)) ?_
  intro he
  have hu := eq_univ_of_card _ (he.trans (Fintype.card_fin _).symm)
  obtain ⟨a,b,ha,hb,hab⟩ := outside_edge G hG hnb v
  have ha' := (mem_union.mp (hu.symm ▸ (mem_univ a) :
    a ∈ G.neighborFinset v ∪ G.neighborFinset w)).resolve_left ha
  have hb' := (mem_union.mp (hu.symm ▸ (mem_univ b) :
    b ∈ G.neighborFinset v ∪ G.neighborFinset w)).resolve_left hb
  exact no_common G hG hab w ((mem_neighborFinset _ _ _).mp ha').symm
    ((mem_neighborFinset _ _ _).mp hb').symm

private lemma sum_neighbors :
    (∑ v, ∑ w ∈ G.neighborFinset v, (G.degree w : ℝ)) = ∑ v, (G.degree v : ℝ)^2 := by
  simp_rw [neighborFinset_eq_filter, sum_filter]
  rw [sum_comm]
  refine sum_congr rfl fun v _ => ?_
  simp_rw [show ∀ w, G.Adj w v ↔ G.Adj v w from fun w => ⟨Adj.symm, Adj.symm⟩]
  rw [← sum_filter, ← neighborFinset_eq_filter, sum_const, nsmul_eq_mul,
    card_neighborFinset_eq_degree, sq]

theorem nonbip_Z (hG : G.CliqueFree 3) (hnb : ¬ Bicol G) :
    Z G ≤ ((n:ℝ)-1)*edges G := by
  have h : (∑ v, (G.degree v : ℝ)^2) ≤ ∑ v, (G.degree v : ℝ) * ((n:ℝ)-1-G.degree v) := by
    rw [← sum_neighbors]
    refine sum_le_sum fun v _ => ?_
    calc
      _ ≤ ∑ _w ∈ G.neighborFinset v, ((n : ℝ) - 1 - G.degree v) := by
        apply sum_le_sum
        intro w hw
        have h' : (G.degree v : ℝ) + G.degree w + 1 ≤ n := by
          exact_mod_cast Nat.succ_le_of_lt (nonbip_adj_sum G hG hnb ((mem_neighborFinset _ _ _).mp hw))
        linarith
      _ = _ := by rw [sum_const, nsmul_eq_mul, card_neighborFinset_eq_degree]
  simp_rw [mul_sub, ← sq, sum_sub_distrib, ← sum_mul, edge_degree_sum] at h
  unfold Z
  linarith only [h]

theorem nonbip_degree (hG : G.CliqueFree 3) (hnb : ¬ Bicol G) (v : Fin n) :
    G.degree v + 3 ≤ n := by
  obtain ⟨x,y,hx,hy,hxy⟩ := outside_edge G hG hnb v
  have hx' : x ≠ v := by
    rintro rfl
    exact hy ((mem_neighborFinset _ _ _).mpr hxy)
  have hy' : y ≠ v := by
    rintro rfl
    exact hx ((mem_neighborFinset _ _ _).mpr hxy.symm)
  have hv : v ∉ insert x (insert y (G.neighborFinset v)) := by
    simp [Ne.symm hx', Ne.symm hy']
  have hs := card_le_univ (insert v (insert x (insert y (G.neighborFinset v))))
  rw [card_insert_of_notMem hv, Fintype.card_fin] at hs
  rw [(internal_bound G hG hx hy hxy).1] at hs
  exact hs

theorem nonbip_seven (H : SimpleGraph (Fin 7)) [DecidableRel H.Adj]
    (hH : H.CliqueFree 3) (hnb : ¬ Bicol H) (he : H.edgeFinset.card = 10) (v : Fin 7) :
    H.degree v ≤ 3 := by
  by_contra! h
  have hv := nonbip_degree H hH hnb v
  have h4 : H.degree v = 4 := by omega
  obtain ⟨x,y,hx,hy,hxy⟩ := outside_edge H hH hnb v
  let s := insert x (insert y (H.neighborFinset v))
  obtain ⟨hc,hi⟩ := internal_bound H hH hx hy hxy
  have hm (w) : H.degree w ≤ H.degree v := by
    have := nonbip_degree H hH hnb w
    omega
  have hb := cover_estimate H s (H.degree v) hm hi
  change s.card = _ at hc
  rw [card_compl, Fintype.card_fin, hc, h4, he] at hb
  norm_num at hb

end Six
