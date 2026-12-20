module
public import Six.Reduce
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph

/-!
The exceptional graph. Its degrees are constant, so its score reduces to
counting connected sets. Test membership between the sufficient condition
of having radius at most two and the necessary condition of no isolated
vertex. The two counts agree on the pentagon for all four group sizes.
-/

@[expose] public section
noncomputable section
namespace Six
open Finset SimpleGraph CS

theorem cycle5_free : (cycleGraph 5).CliqueFree 3 := by
  intro s hs
  obtain ⟨a,b,c,hab,hac,hbc,_⟩ := is3Clique_iff.mp hs
  exact (show ∀ x y z, (cycleGraph 5).Adj x y → (cycleGraph 5).Adj x z →
    ¬ (cycleGraph 5).Adj y z by decide) a b c hab hac hbc

theorem cycle5_not_turan : ¬Nonempty (cycleGraph 5 ≃g turanGraph 5 2) := by
  rintro ⟨e⟩
  have hh := edges_iso e
  rw [red_turan_product] at hh
  have hc := edge_degree_sum (cycleGraph 5)
  simp_rw [cycleGraph_degree_three_le, hh] at hc
  norm_num at hc

private def pentUpper (k : ℕ) :=
  ((univ : Finset (Fin 5)).powersetCard k).filter
    (fun s => ∀ v ∈ s, ∃ w ∈ s, (cycleGraph 5).Adj v w)

private def pentLower (k : ℕ) :=
  ((univ : Finset (Fin 5)).powersetCard k).filter
    (fun s => ∃ v ∈ s, ∀ w ∈ s, v = w ∨ (cycleGraph 5).Adj v w ∨
      ∃ x ∈ s, (cycleGraph 5).Adj v x ∧ (cycleGraph 5).Adj x w)

private lemma pent_sub {k : ℕ} (hk : 2 ≤ k) :
    pentLower k ⊆ sets (cycleGraph 5) k ∧ sets (cycleGraph 5) k ⊆ pentUpper k := by
  constructor
  · intro s hs
    obtain ⟨h, v, hv, hh⟩ := mem_filter.mp hs
    refine (mem_sets_iff _).mpr ⟨(mem_powersetCard.mp h).2, ?_⟩
    let u : (s : Set (Fin 5)) := ⟨v,hv⟩
    refine (connected_iff_exists_forall_reachable _).mpr ⟨u, fun w => ?_⟩
    rcases hh w w.property with hvw|hvw|⟨x,hx,hvx,hxw⟩
    · have he : u = w := Subtype.ext hvw
      rw [he]
    · exact Adj.reachable (induce_adj.mpr hvw)
    · let y : (s : Set (Fin 5)) := ⟨x,hx⟩
      exact Reachable.trans (v := y) (Adj.reachable (induce_adj.mpr hvx))
        (Adj.reachable (induce_adj.mpr hxw))
  · intro s hs
    obtain ⟨hc, hconn⟩ := (mem_sets_iff _).mp hs
    refine mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _, hc⟩, fun v hv => ?_⟩
    have : Nontrivial (s : Set (Fin 5)) :=
      Set.nontrivial_coe_sort.mpr (one_lt_card_iff_nontrivial.mp (by omega : 1 < s.card)).coe
    obtain ⟨x, hx⟩ := hconn.preconnected.exists_adj_of_nontrivial ⟨v,hv⟩
    exact ⟨x, x.property, hx⟩

private lemma pent_score {k t : ℕ} (hk : 2 ≤ k)
    (hu : (pentUpper k).card = t) (hl : (pentLower k).card = t) :
    f (cycleGraph 5) k = (t:ℝ) * 2 / N 5 k := by
  obtain ⟨h₁,h₂⟩ := pent_sub hk
  have hc : (sets (cycleGraph 5) k).card = t :=
    le_antisymm ((card_le_card h₂).trans_eq hu) (hl.symm.le.trans (card_le_card h₁))
  have hs : score (cycleGraph 5) k = (t:ℝ) * (Real.sqrt k * 2) := by
    rw [← hc, ← nsmul_eq_mul, ← sum_const]
    apply sum_congr rfl
    intro s h
    rw [weight]
    simp_rw [cycleGraph_degree_three_le]
    rw [sum_const, nsmul_eq_mul, ((mem_sets_iff _).mp h).1, Real.sqrt_mul (Nat.cast_nonneg _),
      Real.sqrt_sq (by positivity), Nat.cast_ofNat]
  have hp : (0:ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  rw [f, hs]
  congr 1
  field_simp

set_option maxHeartbeats 1000000 in
theorem cycle5_pair : f (cycleGraph 5) 2 = 1 := by
  rw [pent_score (k:=2) (t:=5) (by decide) (by decide +kernel) (by decide +kernel)]
  norm_num [N, Nat.choose]

set_option maxHeartbeats 1000000 in
theorem cycle5_triple : f (cycleGraph 5) 3 = 1 := by
  rw [pent_score (k:=3) (t:=5) (by decide) (by decide +kernel) (by decide +kernel)]
  norm_num [N, Nat.choose]

set_option maxHeartbeats 1000000 in
theorem cycle5_four : f (cycleGraph 5) 4 = 2 := by
  rw [pent_score (k:=4) (t:=5) (by decide) (by decide +kernel) (by decide +kernel)]
  norm_num [N, Nat.choose]

set_option maxHeartbeats 1000000 in
theorem cycle5_five : f (cycleGraph 5) 5 = 2 := by
  rw [pent_score (k:=5) (t:=1) (by decide) (by decide +kernel) (by decide +kernel)]
  norm_num [N, Nat.choose]

end Six
