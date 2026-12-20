module
import Solution

/-!
Independent alignment check. Use the raw Euclidean weight and spell out the
ranges directly, avoiding the nested numerical thresholds in Solution.
This file imports the proofs. It is never imported by the proofs.
-/

open SimpleGraph Finset CS Six
open scoped Classical
noncomputable section
namespace Alignment

variable {n k : ℕ}

example (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    score G k = ∑ s ∈ (univ.powersetCard k).filter
      (fun s : Finset (Fin n) => (G.induce (↑s : Set (Fin n))).Connected),
      Real.sqrt (∑ x ∈ s, (G.degree x : ℝ)^2) := by
  rfl

/-- Entire classification written with each range explicit.
Both eligibility and uniqueness are part of IsSecond. -/
theorem draft (hn : 4 ≤ n) (hk : 2 ≤ k) (hkn : k ≤ n) :
    ∃ (c d : Fin n → Fin 2) (x y : Fin n),
      part c 0 = n/2 ∧ part c 1 = n-n/2 ∧
      part d 0 = n/2-1 ∧ part d 1 = n-n/2+1 ∧
      c x = 0 ∧ c y = 1 ∧
      (if n = 5 ∧ k = 4 then IsSecond (cycleGraph n) k
       else if n%2 = 0 ∨
          (5 ≤ n ∧ n ≤ 9 ∧ k ≤ 4) ∨
          (11 ≤ n ∧ n ≤ 19 ∧ k ≤ 5) ∨
          (21 ≤ n ∧ n ≤ 51 ∧ k ≤ 6) ∨
          (53 ≤ n ∧ k ≤ 7)
        then IsSecond (multi d) k else IsSecond (cut c x y) k) := by
  obtain ⟨c,d,x,y,hc,hd,hx,hy,_⟩ := witnesses hn
  have hc' := parts_two c
  have hd' := parts_two d
  rw [Fintype.card_fin] at hc' hd'
  refine ⟨c,d,x,y,hc,by omega,hd,by omega,hx,hy,?_⟩
  split
  · next h =>
      rcases h with ⟨rfl,rfl⟩
      exact pentagon
  · split
    · exact move_runner_up hn hk hkn (by omega) (by split_ifs <;> omega) d hd
    exact deletion_runner_up hn hk hkn (by omega) (by split_ifs <;> omega) c hc x y hx hy

#print axioms draft

end Alignment
