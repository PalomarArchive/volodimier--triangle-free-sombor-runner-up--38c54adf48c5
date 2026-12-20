module
public import Six.ReduceCycle

/-!
The small non-bipartite cases. Any non-bipartite graph has a vertex with at
least two neighbours. At order five, these neighbours, the chosen vertex,
and the two endpoints of an outside edge exhaust the whole graph. Each of
the endpoints must meet the neighbourhood, yielding the pentagon.
-/

@[expose] public section
noncomputable section
namespace Six
open Finset SimpleGraph CS

private lemma two_neighbours {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hnb : ¬Bicol G) : ∃ v, 2 ≤ G.degree v := by
  by_contra! h
  have uniq {x y z : Fin n} (hxy : G.Adj x y) (hxz : G.Adj x z) : y = z := by
    have hc : (G.neighborFinset x).card ≤ 1 := by rw [card_neighborFinset_eq_degree]; exact Nat.le_of_lt_succ (h x)
    exact card_le_one.mp hc y ((mem_neighborFinset _ _ _).mpr hxy)
      z ((mem_neighborFinset _ _ _).mpr hxz)
  let c : Fin n → Fin 2 := fun v => if ∃ w, G.Adj v w ∧ v < w then 0 else 1
  have mono {x y : Fin n} (hxy : G.Adj x y) (hlt : x < y) : c x ≠ c y := by
    have ha : ∃ w, G.Adj x w ∧ x < w := ⟨y,hxy,hlt⟩
    have hb : ¬∃ w, G.Adj y w ∧ y < w := by
      rintro ⟨w,hyw,hy⟩
      exact hlt.not_ge ((uniq hxy.symm hyw).symm ▸ hy.le)
    simp only [c, ha, hb, ite_true, ite_false]
    decide
  apply hnb
  refine ⟨c, fun x y hxy => ?_⟩
  rcases hxy.ne.lt_or_gt with h'|h'
  · exact mono hxy h'
  · exact Ne.symm (mono hxy.symm h')

theorem bip_four (G : SimpleGraph (Fin 4)) [DecidableRel G.Adj] (hG : G.CliqueFree 3) : Bicol G := by
  by_contra hnb
  obtain ⟨v,hv⟩ := two_neighbours G hnb
  have := nonbip_degree G hG hnb v
  omega

variable (G : SimpleGraph (Fin 5)) [DecidableRel G.Adj]

private lemma meets_neighbours (hG : G.CliqueFree 3) (hnb : ¬Bicol G)
    {z x y : Fin 5} (hz : 2 ≤ G.degree z)
    (hx : x ∉ G.neighborFinset z) (hy : y ∉ G.neighborFinset z) (hxy : G.Adj x y) :
    ∃ v ∈ G.neighborFinset z, G.Adj x v := by
  have hxz : x ≠ z := by
    rintro rfl
    exact hy ((mem_neighborFinset _ _ _).mpr hxy)
  have hyz : y ≠ z := by
    rintro rfl
    exact hx ((mem_neighborFinset _ _ _).mpr hxy.symm)
  let U := insert x (G.neighborFinset z)
  have hcover : insert z (insert y U) = univ := by
    apply eq_univ_of_card
    have hzy : z ∉ insert y U := by simp [U, hyz.symm, hxz.symm]
    have hy' : y ∉ U := by simp only [U, mem_insert, hxy.ne', hy, or_self, not_false_eq_true]
    rw [card_insert_of_notMem hzy, card_insert_of_notMem hy', card_insert_of_notMem hx,
      card_neighborFinset_eq_degree, Fintype.card_fin]
    have := nonbip_degree G hG hnb z
    omega
  by_contra! hh
  have both {a b : Fin 5} (ha : a ∈ U) (hb : b ∈ U) (hab : G.Adj a b) : False := by
    rcases mem_insert.mp ha with hax|ha' <;> rcases mem_insert.mp hb with hbx|hb'
    · exact hab.ne (hax.trans hbx.symm)
    · exact hh _ hb' (hax ▸ hab)
    · exact hh _ ha' (hbx ▸ hab.symm)
    · exact no_common G hG hab z ((mem_neighborFinset _ _ _).mp ha').symm
        ((mem_neighborFinset _ _ _).mp hb').symm
  have neither {a : Fin 5} (ha : a ∉ U) : a = z ∨ a = y := by
    have hu : a ∈ insert z (insert y U) := hcover.symm ▸ mem_univ a
    simpa only [mem_insert, ha, or_false] using hu
  let c : Fin 5 → Fin 2 := fun v => if v ∈ U then 0 else 1
  apply hnb
  refine ⟨c, fun a b hab => ?_⟩
  change c a ≠ c b
  by_cases ha : a ∈ U <;> by_cases hb : b ∈ U
  · exact False.elim (both ha hb hab)
  · simp only [c, ha, hb, ite_true, ite_false]; decide
  · simp only [c, ha, hb, ite_true, ite_false]; decide
  · rcases neither ha with rfl|rfl <;> rcases neither hb with rfl|rfl
    · exact False.elim (hab.ne rfl)
    · exact False.elim (hy ((mem_neighborFinset _ _ _).mpr hab))
    · exact False.elim (hy ((mem_neighborFinset _ _ _).mpr hab.symm))
    · exact False.elim (hab.ne rfl)

omit [DecidableRel G.Adj] in
private lemma pent_iso (hG : G.CliqueFree 3) (z u x y w : Fin 5)
    (hzu : G.Adj z u) (hux : G.Adj u x) (hxy : G.Adj x y)
    (hyw : G.Adj y w) (hwz : G.Adj w z) :
    Nonempty (G ≃g cycleGraph 5) := by
  have hzx : ¬ G.Adj z x := fun h => no_common G hG h u hzu hux.symm
  have hzy : ¬ G.Adj z y := fun h => no_common G hG h w hwz.symm hyw
  have huy : ¬ G.Adj u y := fun h => no_common G hG h x hux hxy.symm
  have huw : ¬ G.Adj u w := fun h => no_common G hG h z hzu.symm hwz
  have hxw : ¬ G.Adj x w := fun h => no_common G hG h y hxy hyw.symm
  have hnzx : z ≠ x := fun h => hzy (h.symm ▸ hxy)
  have hnzy : z ≠ y := fun h => hzx (h.symm ▸ hxy.symm)
  have hnuy : u ≠ y := fun h => huw (h.symm ▸ hyw)
  have hnuw : u ≠ w := fun h => huy (h.symm ▸ hyw.symm)
  have hnxw : x ≠ w := fun h => hzx (h.symm ▸ hwz.symm)
  let p : Fin 5 → Fin 5 := ![z,u,x,y,w]
  have hi : Function.Injective p := by
    intro i j
    fin_cases i <;> fin_cases j <;> simp [p] <;> first
      | assumption
      | exact hzu.ne
      | exact hux.ne
      | exact hxy.ne
      | exact hyw.ne
      | exact hwz.ne
      | exact hzu.ne'
      | exact hux.ne'
      | exact hxy.ne'
      | exact hyw.ne'
      | exact hwz.ne'
      | exact hnzx.symm
      | exact hnzy.symm
      | exact hnuy.symm
      | exact hnuw.symm
      | exact hnxw.symm
  let e := Equiv.ofBijective p ⟨hi, Finite.surjective_of_injective hi⟩
  have hp : (cycleGraph 5) ≃g G := by
    refine ⟨e,?_⟩
    intro i j
    change G.Adj (p i) (p j) ↔ _
    fin_cases i <;> fin_cases j <;>
      simp [p, hzu, hux, hxy, hyw, hwz, hzu.symm, hux.symm, hxy.symm, hyw.symm, hwz.symm,
        hzx, hzy, huy, huw, hxw, mt Adj.symm hzx, mt Adj.symm hzy, mt Adj.symm huy,
        mt Adj.symm huw, mt Adj.symm hxw] <;> decide
  exact ⟨hp.symm⟩

theorem nonbip_five (hG : G.CliqueFree 3) (hnb : ¬Bicol G) :
    Nonempty (G ≃g cycleGraph 5) := by
  obtain ⟨z,hz⟩ := two_neighbours G hnb
  obtain ⟨x,y,hx,hy,hxy⟩ := outside_edge G hG hnb z
  obtain ⟨v,hv,hxv⟩ := meets_neighbours G hG hnb hz hx hy hxy
  obtain ⟨w,hw,hyw⟩ := meets_neighbours G hG hnb hz hy hx hxy.symm
  exact pent_iso G hG z v x y w ((mem_neighborFinset _ _ _).mp hv) hxv.symm hxy hyw
    ((mem_neighborFinset _ _ _).mp hw).symm

end Six
