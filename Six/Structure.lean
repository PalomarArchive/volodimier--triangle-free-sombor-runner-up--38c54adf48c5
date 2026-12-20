module
public import Six.StructureStrict

/-!
The balanced split reduces to a single edge deletion, and the next
split reduces to the complete bipartite graph on those two parts.
-/

@[expose] public section
noncomputable section
namespace Six
open Finset CS SimpleGraph

variable {n k : ℕ}

private theorem sub_cut {b : Fin n → Fin 2} {G : SimpleGraph (Fin n)} (h : G ≤ multi b)
    (hne : ¬ multi b ≤ G) :
    ∃ v w, b v = 0 ∧ b w = 1 ∧ G ≤ cut b v w := by
  have he : ∃ v w, (multi b).Adj v w ∧ ¬ G.Adj v w := by
    simpa only [le_iff_adj, not_forall, exists_prop] using hne
  obtain ⟨v, w, hvw, hmiss⟩ := he
  have hor : ∃ i j, b i = 0 ∧ b j = 1 ∧ ¬ G.Adj i j := by
    have swap : ∀ a b : Fin 2, a ≠ b → (a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 0) := by decide
    rcases swap (b v) (b w) hvw with ⟨hv, hw⟩ | ⟨hv, hw⟩
    · exact ⟨v, w, hv, hw, hmiss⟩
    · exact ⟨w, v, hw, hv, fun e => hmiss e.symm⟩
  obtain ⟨i, j, hi, hj, hne⟩ := hor
  refine ⟨i,j,hi,hj,fun u t hut => ⟨h hut, ?_⟩⟩
  intro adj
  rcases ((edge_adj i j u t).mp adj).1 with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact hne hut
  · exact hne hut.symm

/-- Disjunction of the two sharp comparisons for the near-balanced splits.
The hypotheses on part sizes also permit disconnected subgraphs. -/
theorem near_parts (hn : 4 ≤ n) (hk : 2 ≤ k) (hkn : k ≤ n)
    {c d : Fin n → Fin 2} (hc : part c 0 = n/2) (hd : part d 0 = n/2-1)
    (x y : Fin n) (hx : c x = 0) (hy : c y = 1)
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hne : ¬ Nonempty (G ≃g turanGraph n 2))
    (hb : ∃ b : Fin n → Fin 2, G ≤ multi b ∧ (part b 0=n/2 ∨ part b 0=n/2-1)) :
    (f G k ≤ f (multi d) k ∧ (f G k = f (multi d) k ↔ Nonempty (G ≃g multi d))) ∨
    (f G k ≤ f (cut c x y) k ∧ (f G k = f (cut c x y) k ↔ Nonempty (G ≃g cut c x y))) := by
  obtain ⟨b, h, hb | hb⟩ := hb
  · have hnot : ¬ multi b ≤ G := by
      intro h'
      exact hne ((le_antisymm h h').symm ▸ balanced_iso hb)
    obtain ⟨v,w,hv,hw,hcut⟩ := sub_cut h hnot
    exact Or.inr (subgraph_compare (cut_centres hn hb hv hw) hk hkn hcut
      (same_cut_iso (hb.trans hc.symm) hv hw hx hy))
  · have hs := parts_two b
    rw [Fintype.card_fin] at hs
    exact Or.inl (subgraph_compare (multi_centres (by omega) (by omega)) hk hkn h
      (same_sizes_iso (hb.trans hd.symm)))

end Six
