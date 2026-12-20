module
public import Six.LossDefs
@[expose] public section
noncomputable section
namespace Six
open Finset SimpleGraph CS

variable {n k : ℕ} {c : Fin n → Fin 2} {x y : Fin n}

theorem cut_swap (c : Fin n → Fin 2) (x y : Fin n) : cut c x y = cut c y x := by
  unfold cut
  rw [edge_comm]

theorem cut_adj_iff {p q : Fin n} :
    (cut c x y).Adj p q ↔ c p ≠ c q ∧ ¬(p = x ∧ q = y ∨ p = y ∧ q = x) := by
  rw [cut, sdiff_adj, edge_adj]
  exact ⟨fun h => ⟨h.1, fun he => h.2 ⟨he,h.1.ne⟩⟩,
    fun h => ⟨h.1, fun he => h.2 he.1⟩⟩

private theorem cut_degree_left (hxy : c x ≠ c y) :
    (cut c x y).degree x = (multi c).degree x - 1 := by
  have he : (cut c x y).neighborFinset x = ((multi c).neighborFinset x).erase y := by
    ext z
    rw [mem_neighborFinset, mem_erase, mem_neighborFinset, cut_adj_iff]
    change _ ↔ z ≠ y ∧ c x ≠ c z
    simp [ne_of_apply_ne c hxy, and_comm]
  rw [← card_neighborFinset_eq_degree, he, card_erase_of_mem, card_neighborFinset_eq_degree]
  exact ((multi c).mem_neighborFinset x y).mpr hxy

theorem cut_degree (hxy : c x ≠ c y) (v : Fin n) :
    (cut c x y).degree v = if v = x ∨ v = y then (multi c).degree v - 1 else (multi c).degree v := by
  split
  · next h =>
      rcases h with rfl | rfl
      · exact cut_degree_left hxy
      · have he : (cut c x v).degree v = (cut c v x).degree v := by
          rw [← card_neighborFinset_eq_degree, ← card_neighborFinset_eq_degree]
          congr 1
          ext q
          rw [mem_neighborFinset,mem_neighborFinset,cut_swap]
        rw [he]
        exact cut_degree_left hxy.symm
  · next h =>
      rw [← card_neighborFinset_eq_degree, ← card_neighborFinset_eq_degree]
      congr 1
      ext z
      rw [mem_neighborFinset, mem_neighborFinset, cut_adj_iff]
      exact ⟨And.left,fun hv => ⟨hv,fun he => h (he.imp And.left And.left)⟩⟩

end Six
