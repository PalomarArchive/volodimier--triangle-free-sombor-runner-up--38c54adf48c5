module

public import Six.Basic

/-!
The disconnected-set correction in complete bipartite graphs.
The identities hold even at the boundary where a binomial coefficient vanishes.
-/
@[expose] public section
noncomputable section
namespace Six
open CS

variable {n m k i : ℕ}

theorem bin_nonneg (m i : ℕ) : 0 ≤ N m i := Nat.cast_nonneg _

theorem bin_pos (h : i ≤ m) : 0 < N m i := Nat.cast_pos.mpr (Nat.choose_pos h)

theorem bin_zero (h : m < i) : N m i = 0 := by
  simp [N, Nat.choose_eq_zero_of_lt h]

theorem bin_diag (m i : ℕ) :
    ((m:ℝ)+1) * N m i = ((i:ℝ)+1) * N (m+1) (i+1) := by
  unfold N
  rw [mul_comm ((i:ℝ)+1)]
  exact_mod_cast Nat.add_one_mul_choose_eq m i

theorem bin_next (m i : ℕ) :
    ((m:ℝ)-i) * N m i = ((i:ℝ)+1) * N m (i+1) := by
  have h := bin_diag m i
  unfold N at *
  rw [Nat.choose_succ_succ'] at h
  push_cast at h
  linarith only [h]

theorem bin_step {m i : ℕ} (hm : 1 ≤ m) :
    (m:ℝ) * N (m-1) i = ((m:ℝ)-i) * N m i := by
  have h := bin_diag (m-1) i
  rw [Nat.sub_add_cancel hm, Nat.cast_sub hm, Nat.cast_one, sub_add_cancel] at h
  exact h.trans (bin_next m i).symm

theorem bin_mph {m k : ℕ} (hk : 2 ≤ k) :
    ((m:ℝ)+2-k)*N m (k-2) = ((k:ℝ)-1)*N m (k-1) := by
  have h := bin_next m (k-2)
  rw [show k-2+1 = k-1 by omega, Nat.cast_sub hk, Nat.cast_ofNat] at h
  linarith only [h]

theorem bin_pascal (m : ℕ) (hk : 1 ≤ k) : N (m+1) k = N m k + N m (k-1) := by
  simp [N, add_comm, Nat.choose_succ_left m k (by omega : 0 < k)]

def gapEven (m k : ℕ) : ℝ :=
  ((m:ℝ)+1)*N (m-1) k + ((m:ℝ)-1)*N (m+1) k - ((m:ℝ)*N m k + (m:ℝ)*N m k)

def gapOdd (m k : ℕ) : ℝ :=
  ((m:ℝ)+2)*N (m-1) k + ((m:ℝ)-1)*N (m+2) k -
    (((m:ℝ)+1)*N m k + (m:ℝ)*N (m+1) k)

theorem gapEven_formula (hm : 60 ≤ m) (hk : 2 ≤ k) :
    gapEven m k = ((k:ℝ)-3+((k:ℝ)-1)/m)*N m (k-1) := by
  have hpos : 0 < (m:ℝ) := by exact_mod_cast (show 0 < m by omega)
  have h₁ := bin_pascal (m-1) (show 1 ≤ k by omega)
  rw [Nat.sub_add_cancel (by omega : 1 ≤ m)] at h₁
  have h₂ := bin_step (i:=k-1) (show 1 ≤ m by omega)
  rw [Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one] at h₂
  unfold gapEven
  rw [bin_pascal m (by omega : 1 ≤ k), h₁]
  field_simp
  linear_combination - ((m:ℝ)+1) * h₂

theorem gapOdd_formula (hm : 60 ≤ m) (hk : 2 ≤ k) :
    gapOdd m k = (2*(k:ℝ)-6+2*((k:ℝ)-1)/m)*N m (k-1) +
      ((k:ℝ)-3)*N m (k-2) := by
  have hpos : 0 < (m:ℝ) := by exact_mod_cast (show 0 < m by omega)
  have h₁ := bin_pascal (m-1) (show 1 ≤ k by omega)
  rw [Nat.sub_add_cancel (by omega : 1 ≤ m)] at h₁
  have h₂ := bin_step (i:=k-1) (show 1 ≤ m by omega)
  rw [Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one] at h₂
  unfold gapOdd
  rw [bin_pascal (m+1) (by omega : 1 ≤ k), bin_pascal m (by omega : 1 ≤ k),
    bin_pascal m (by omega : 1 ≤ k-1), show k-1-1 = k-2 by omega, h₁]
  field_simp
  linear_combination - ((m:ℝ)+2) * h₂ + (m:ℝ) * bin_mph (m:=m) hk

theorem bin_cancellation (hm : 60 ≤ m) (hk : 2 ≤ k) :
    ((m:ℝ)+1)*N (m-1) (k-2) + (m:ℝ)*N m (k-2) - gapOdd m k =
    4*N m (k-1) + ((k:ℝ)-2)/m*N m (k-2) := by
  have hpos : 0 < (m:ℝ) := by exact_mod_cast (show 0 < m by omega)
  have h := bin_step (i:=k-2) (show 1 ≤ m by omega)
  rw [Nat.cast_sub hk, Nat.cast_ofNat] at h
  rw [gapOdd_formula hm hk]
  field_simp
  linear_combination ((m:ℝ)+1) * h + (2*(m:ℝ)+2) * bin_mph (m:=m) hk

end Six
