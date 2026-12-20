module
public import Six.ClassificationBase
public import Six.ReduceFive

/-!
Select the unique second-place isomorphism class. The only exceptional
case is the five-cycle when four vertices are chosen.
-/

@[expose] public section
noncomputable section
namespace Six
open SimpleGraph CS

variable {n k : ℕ}

/-- The two candidate graphs suffice outside the pentagon exception. -/
theorem general_case (hn : 4 ≤ n) (hk : 2 ≤ k) (hkn : k ≤ n)
    {c d : Fin n → Fin 2} (hc : part c 0 = n/2) (hd : part d 0 = n/2-1)
    (x y : Fin n) (hx : c x = 0) (hy : c y = 1)
    (hit : Criteria k c d x y) (hex : n ≠ 5 ∨ k ≠ 4)
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hG : G.CliqueFree 3) (hne : ¬Nonempty (G ≃g turanGraph n 2)) :
    if moveWins n k then
      f G k ≤ f (multi d) k ∧ (f G k = f (multi d) k ↔ Nonempty (G ≃g multi d))
    else
      f G k ≤ f (cut c x y) k ∧ (f G k = f (cut c x y) k ↔ Nonempty (G ≃g cut c x y)) := by
  have sub : Compared G (multi d) k ∨ Compared G (cut c x y) k := by
    rcases graph_alternatives hn hk hkn hc hd x y hx hy hit G hG hne with h | h | ⟨hl, hnb⟩
    · exact .inl h
    · exact .inr h
    rcases show n = 4 ∨ n = 5 by omega with rfl | rfl
    · exact (hnb (bip_four G hG)).elim
    have hc5 := f_of_iso (nonbip_five G hG hnb) k
    obtain ⟨hm, _, he⟩ := hit.five rfl
    interval_cases k
    · exact .inl (Compared.of_lt ((hc5.trans cycle5_pair).trans_lt (hm (by decide))))
    · exact .inl (Compared.of_lt ((hc5.trans cycle5_triple).trans_lt (hm (by decide))))
    · omega
    · exact .inr (Compared.of_lt ((hc5.trans cycle5_five).trans_lt (he rfl)))
  split_ifs with hw
  · exact sub.elim id (fun h => h.of_step (hit.move hex hw))
  · exact sub.elim (fun h => h.of_step (hit.erase hw)) id

/-- At five vertices and group size four both near-balanced candidates
score strictly less than the pentagon. -/
theorem cycle_case {c d : Fin 5 → Fin 2} (hc : part c 0 = 5/2) (hd : part d 0 = 5/2-1)
    (x y : Fin 5) (hx : c x = 0) (hy : c y = 1)
    (hit : Criteria 4 c d x y)
    (G : SimpleGraph (Fin 5)) [DecidableRel G.Adj]
    (hG : G.CliqueFree 3) (hne : ¬Nonempty (G ≃g turanGraph 5 2)) :
    f G 4 ≤ f (cycleGraph 5) 4 ∧ (f G 4 = f (cycleGraph 5) 4 ↔ Nonempty (G ≃g cycleGraph 5)) := by
  obtain ⟨ha, he⟩ := (hit.five rfl).2.1 rfl
  rcases graph_alternatives (by decide) (by decide) (by decide) hc hd x y hx hy hit G hG hne with
    h | h | ⟨_, hnb⟩
  · exact h.of_step (ha.trans_eq cycle5_four.symm)
  · exact h.of_step (he.trans_eq cycle5_four.symm)
  · exact Compared.of_iso (nonbip_five G hG hnb)

end Six
