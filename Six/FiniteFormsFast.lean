module
public import Six.FiniteFormsFastDefs
@[expose] public section
noncomputable section
namespace Six
open Finset

private theorem fastFact_eq (n : ℕ) : fastFact n = n.factorial := by
  induction n with
  | zero => rfl
  | succ n ih => rw [fastFact, Nat.factorial_succ, ih]

theorem quickC_eq (n k : ℕ) : quickC n k = n.choose k := by
  unfold quickC
  split
  · next h => rw [Nat.choose_eq_factorial_div_factorial h, fastFact_eq, fastFact_eq, fastFact_eq]
  · next h => exact (Nat.choose_eq_zero_of_lt (by omega)).symm

/-- All suggested roots are checked by integer inequalities against the
original radicand. The width of the intervals is immaterial to soundness. -/
theorem rootN_bounds (z k a : ℕ) (hk : 0 < k) :
    (rootN z k a false:ℝ) ≤ digits * Real.sqrt ((z:ℝ)/k) ∧
    (digits:ℝ) * Real.sqrt ((z:ℝ)/k) ≤ rootN z k a true := by
  have hp : (0:ℝ) < k := by exact_mod_cast hk
  have hsq : ((digits:ℝ) * Real.sqrt ((z:ℝ)/k))^2 = ↑(z*digits*digits : ℕ) / (k:ℝ) := by
    rw [mul_pow, Real.sq_sqrt (by positivity), ← mul_div_assoc]
    push_cast
    ring
  have lo : rootN z k a false * rootN z k a false * k ≤ z*digits*digits := by
    simp only [rootN, Bool.false_eq_true, ↓reduceIte]
    generalize rootGuess _ _ _ = guess
    split
    · assumption
    · simp
  have hi : z*digits*digits ≤ rootN z k a true * rootN z k a true * k := by
    simp only [rootN, ↓reduceIte]
    generalize rootGuess _ _ _ = guess
    split
    · assumption
    · have h : z ≤ (z+1)*(z+1)*k := by
        calc
          z ≤ z+1 := Nat.le_succ _
          _ ≤ (z+1)*(z+1) := Nat.le_mul_of_pos_right _ (by omega)
          _ ≤ (z+1)*(z+1)*k := Nat.le_mul_of_pos_right _ hk
      calc
        _ ≤ ((z+1)*(z+1)*k)*digits*digits := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ h)
        _ = _ := by ring
  constructor
  · apply le_of_sq_le_sq _ (by positivity)
    rw [hsq, le_div_iff₀ hp, pow_two]
    exact_mod_cast lo
  · apply le_of_sq_le_sq _ (by positivity)
    rw [hsq, div_le_iff₀ hp, pow_two]
    exact_mod_cast hi

private theorem groupsN_sum (a b l r t z k : ℕ) (upper : Bool) (p : ℕ) :
    (groupsN a b l r t z k upper p : ℝ) =
    ∑ i ∈ range p, ↑(a.choose i * b.choose (t-i) : ℕ) *
      (rootN (i*l^2 + (t-i)*r^2 + z) k a upper : ℝ) := by
  induction p with
  | zero => simp [groupsN]
  | succ p ih =>
    rw [groupsN, Nat.cast_add, ih, sum_range_succ, Nat.cast_mul, quickC_eq, quickC_eq,
      pow_two, pow_two, ← Nat.mul_assoc p l l, ← Nat.mul_assoc (t-p) r r]

theorem groupsN_bounds (a b l r t z k : ℕ) (hk : 0 < k) :
    (groupsN a b l r t z k false (t+1) : ℝ) ≤ digits * groups a b l r t z k ∧
    (digits:ℝ) * groups a b l r t z k ≤ groupsN a b l r t z k true (t+1) := by
  rw [groupsN_sum, groupsN_sum, groups, mul_sum]
  constructor
  · refine sum_le_sum fun i _ => ?_
    rw [mul_left_comm (digits:ℝ)]
    exact mul_le_mul_of_nonneg_left (rootN_bounds _ k a hk).1 (Nat.cast_nonneg _)
  · refine sum_le_sum fun i _ => ?_
    rw [mul_left_comm (digits:ℝ)]
    exact mul_le_mul_of_nonneg_left (rootN_bounds _ k a hk).2 (Nat.cast_nonneg _)

theorem fullN_bounds (a b k : ℕ) (hk : 0 < k) :
    (fullN a b k false:ℝ) ≤ digits * fullU a b k ∧
    (digits:ℝ) * fullU a b k ≤ fullN a b k true :=
  groupsN_bounds a b b a k 0 k hk

theorem cutN_bounds (a b k : ℕ) (hk : 0 < k) :
    (cutN a b k false:ℝ) ≤ digits * cutU a b k ∧
    (digits:ℝ) * cutU a b k ≤ cutN a b k true := by
  have h0 := groupsN_bounds (a-1) (b-1) b a k 0 k hk
  have h1 := groupsN_bounds (a-1) (b-1) b a (k-1) ((a-1)^2) k hk
  have h2 := groupsN_bounds (a-1) (b-1) b a (k-1) ((b-1)^2) k hk
  have h3 := groupsN_bounds (a-1) (b-1) b a (k-2) ((b-1)^2 + (a-1)^2) k hk
  simp only [cutN, cutU, Nat.cast_add, mul_add]
  exact ⟨add_le_add (add_le_add (add_le_add h0.1 h1.1) h2.1) h3.1,
    add_le_add (add_le_add (add_le_add h0.2 h1.2) h2.2) h3.2⟩

end Six
