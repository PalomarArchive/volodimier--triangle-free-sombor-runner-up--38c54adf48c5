module
public import Six.ReduceDefs
@[expose] public section
noncomputable section
namespace Six
open SimpleGraph CS

/-- Sufficient inequalities for the two candidates and the few small competitors. -/
structure Criteria {n : ℕ} (k : ℕ) (c d : Fin n → Fin 2) (x y : Fin n) : Prop where
  far : (n:ℝ)*(f (multi c) k - f (multi d) k) < b1 n k
  oddCycle : 6 ≤ n → (n ≠ 7 ∨ 5 ≤ k) → (n:ℝ)*(f (multi c) k - f (multi d) k) < b0 n k
  move : (n ≠ 5 ∨ k ≠ 4) → moveWins n k → f (cut c x y) k < f (multi d) k
  erase : ¬ moveWins n k → f (multi d) k < f (cut c x y) k
  seven : n = 7 → k ≤ 4 → (if k=2 then (1.8:ℝ) else if k=3 then 2.5 else 2.825) < f (multi d) k
  five : n = 5 → ((k ≤ 3 → 1 < f (multi d) k) ∧ (k = 4 → f (multi d) k < 2 ∧ f (cut c x y) k < 2) ∧ (k = 5 → 2 < f (cut c x y) k))

end Six
