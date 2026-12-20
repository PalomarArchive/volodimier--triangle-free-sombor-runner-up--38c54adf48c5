module

public import Six.BinBasic

/-!
Sharp enough estimates for scaled binomial coefficients.
The factor 120/119 is needed only for the first draw at an even order.
At small group sizes we also bound the loss on the successive draws from above
by the sum of their individual relative shortfalls.
-/
@[expose] public section
noncomputable section
namespace Six
open CS

variable {m n i k : ℕ}

private theorem ratio_up (_hm : 1 ≤ m) (hn : 2*m ≤ n+1)
    {a : ℝ} (ha : 0 ≤ a) (h : 2*(m:ℝ) ≤ a*n) (hi : 1 ≤ i) :
    (2:ℝ)^i * N m i ≤ a * N n i := by
  induction i, hi using Nat.le_induction with
  | base => simpa [N] using h
  | succ i hi ih =>
    by_cases hmi : m ≤ i
    · rw [bin_zero (show m < i+1 by omega), mul_zero]
      exact mul_nonneg ha (bin_nonneg _ _)
    have hmn : 2*(m:ℝ) ≤ (n:ℝ)+1 := by exact_mod_cast hn
    have hi' : 1 ≤ (i:ℝ) := by exact_mod_cast hi
    have hm' : (i:ℝ) ≤ m := by exact_mod_cast (show i ≤ m by omega)
    apply le_of_mul_le_mul_left _ (show (0:ℝ) < i+1 by positivity)
    rw [pow_succ]
    have h₁ := mul_le_mul_of_nonneg_left ih (show (0:ℝ) ≤ 2*((m:ℝ)-i) by linarith)
    have h₂ := mul_le_mul_of_nonneg_right
      (show 2*((m:ℝ)-i) ≤ (n:ℝ)-i by linarith) (mul_nonneg ha (bin_nonneg n i))
    linear_combination h₁ + h₂ + a * bin_next n i - (2:ℝ)^i*2 * bin_next m i

private theorem scale_diag (hn : 1 ≤ n) (hk : 1 ≤ k) :
    (n:ℝ) * N (n-1) (k-1) = (k:ℝ) * N n k := by
  have h := bin_diag (n-1) (k-1)
  rw [Nat.sub_add_cancel hn, Nat.sub_add_cancel hk, Nat.cast_sub hn, Nat.cast_sub hk,
    Nat.cast_one, sub_add_cancel, sub_add_cancel] at h
  exact h

private theorem ratio_scale (hn : 1 ≤ n) (hk : 1 ≤ k) (hkn : k ≤ n)
    {a : ℝ} (h : (2:ℝ)^(k-1) * N m (k-1) ≤ a * N (n-1) (k-1)) :
    (n:ℝ) / N n k * N m (k-1) ≤ a * k / 2^(k-1) := by
  have hp := bin_pos hkn
  have h₁ := mul_le_mul_of_nonneg_left h (Nat.cast_nonneg (α:=ℝ) n)
  field_simp
  linear_combination h₁ + a * scale_diag hn hk

theorem bin_P_even (hm : 60 ≤ m) (hk : 2 ≤ k) (hkn : k ≤ 2*m) :
    2*(m:ℝ) / N (2*m) k * N m (k-1) ≤ 120/119 * k / 2^(k-1) := by
  have hh : 60 ≤ (m:ℝ) := by exact_mod_cast hm
  have ha : 2*(m:ℝ) ≤ (120/119)*((2*m-1:ℕ):ℝ) := by
    rw [Nat.cast_sub (by omega : 1 ≤ 2*m)]
    push_cast
    linarith only [hh]
  have h := ratio_up (show 1 ≤ m by omega) (by omega : 2*m ≤ 2*m-1+1)
    (by norm_num : (0:ℝ) ≤ 120/119) ha (show 1 ≤ k-1 by omega)
  simpa only [Nat.cast_mul, Nat.cast_ofNat] using
    ratio_scale (by omega : 1 ≤ 2*m) (by omega) hkn h

theorem bin_P_odd (hm : 60 ≤ m) (hk : 1 ≤ k) (hkn : k ≤ 2*m+1) :
    (2*(m:ℝ)+1) / N (2*m+1) k * N m (k-1) ≤ (k:ℝ) / 2^(k-1) := by
  have h : (2:ℝ)^(k-1) * N m (k-1) ≤ 1 * N (2*m+1-1) (k-1) := by
    by_cases hk' : k = 1
    · simp [hk', N]
    rw [Nat.add_sub_cancel]
    exact ratio_up (by omega) (by omega) zero_le_one (by simp) (by omega)
  simpa only [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_add, Nat.cast_one, one_mul] using
    ratio_scale (by omega : 1 ≤ 2*m+1) hk hkn h

theorem bin_H_odd (hm : 60 ≤ m) (hk : 2 ≤ k) (hkn : k ≤ 2*m+1) :
    (2*(m:ℝ)+1) / N (2*m+1) k * N m (k-2) ≤
    (k:ℝ)*((k:ℝ)-1)/(60*2^(k-2)) := by
  have hk' : (2:ℝ) ≤ k := by exact_mod_cast hk
  by_cases h : m < k-2
  · rw [bin_zero h, mul_zero]
    have hp : (0:ℝ) ≤ (k:ℝ)-1 := by linarith
    positivity
  have hm' : (60:ℝ) ≤ m := by exact_mod_cast hm
  have hmk : (k:ℝ) ≤ (m:ℝ)+2 := by exact_mod_cast (show k ≤ m+2 by omega)
  have he := bin_next (2*m+1) (k-1)
  rw [Nat.sub_add_cancel (by omega : 1 ≤ k), Nat.cast_sub (by omega : 1 ≤ k)] at he
  push_cast at he
  have hle : (60:ℝ) * N (2*m+1) (k-1) ≤ (k:ℝ) * N (2*m+1) k := by
    linarith only [he, mul_le_mul_of_nonneg_right
      (show (60:ℝ) ≤ (2*(m:ℝ)+1) - (k-1:ℝ) by linarith) (bin_nonneg (2*m+1) (k-1))]
  have hl := bin_P_odd hm (by omega : 1 ≤ k-1) (by omega)
  rw [Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one, show k-1-1 = k-2 by omega] at hl
  have hp := bin_pos hkn
  have hp' := bin_pos (by omega : k-1 ≤ 2*m+1)
  field_simp at hl ⊢
  have hkp : (0:ℝ) ≤ (k:ℝ)-1 := by linarith
  linear_combination (60:ℝ) * hl + ((k:ℝ)-1) * hle

private theorem ratio_low (hm : 60 ≤ m) (hi : i ≤ 6) :
    (1-(i:ℝ)*((i:ℝ)-1)/230) * N (2*m) i ≤ (2:ℝ)^i * N m i := by
  induction i with
  | zero => simp [N]
  | succ i ih =>
    have hi' : (i:ℝ) ≤ 5 := by exact_mod_cast (show i ≤ 5 by omega)
    have hm' : (60:ℝ) ≤ m := by exact_mod_cast hm
    have hi0 : 0 ≤ (i:ℝ)*((i:ℝ)-1) := by
      by_cases h : i = 0
      · simp [h]
      have hp : 1 ≤ (i:ℝ) := by exact_mod_cast (show 1 ≤ i by omega)
      exact mul_nonneg (by positivity) (sub_nonneg.mpr hp)
    have hc : (1-((i:ℝ)+1)*((i:ℝ)+1-1)/230) * (2*(m:ℝ)-i) ≤
        2*((m:ℝ)-i)*(1-(i:ℝ)*((i:ℝ)-1)/230) := by
      have h : 0 ≤ (i:ℝ)*(2*(2*(m:ℝ)-i)-230+(i:ℝ)*((i:ℝ)-1)) :=
        mul_nonneg (by positivity) (by linarith only [hi0, hi', hm'])
      linarith only [h]
    have h₁ := mul_le_mul_of_nonneg_right hc (bin_nonneg (2*m) i)
    have h₂ := mul_le_mul_of_nonneg_left (ih (by omega))
      (show (0:ℝ) ≤ 2*((m:ℝ)-i) by linarith)
    apply le_of_mul_le_mul_left _ (show (0:ℝ) < i+1 by positivity)
    rw [Nat.cast_succ, pow_succ]
    have he := bin_next (2*m) i
    push_cast at he
    linear_combination h₁ + h₂ + (2:ℝ)^i*2 * bin_next m i -
      (1-((i:ℝ)+1)*((i:ℝ)+1-1)/230) * he

theorem bin_P_low (hm : 60 ≤ m) (hk : 2 ≤ k) (hk7 : k ≤ 7) :
    (1-((k:ℝ)-1)*((k:ℝ)-2)/230) * k / 2^(k-1) ≤
    (2*(m:ℝ)+1) / N (2*m+1) k * N m (k-1) := by
  have h := ratio_low hm (by omega : k-1 ≤ 6)
  rw [Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one, sub_sub, one_add_one_eq_two] at h
  have hp := bin_pos (show k ≤ 2*m+1 by omega)
  have he := scale_diag (show 1 ≤ 2*m+1 by omega) (show 1 ≤ k by omega)
  rw [Nat.add_sub_cancel] at he
  push_cast at he
  field_simp
  linear_combination 230*((2*(m:ℝ)+1)*h - (1-((k:ℝ)-1)*((k:ℝ)-2)/230)*he)

end Six
