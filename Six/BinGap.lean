module

public import Six.BinRatio

/-!
Numerical envelopes for the loss terms. Multiplication by the respective power
of two leaves polynomials, whose growth past the peak is at most a doubling.
-/
@[expose] public section
noncomputable section
namespace Six
open CS

variable {m k : ℕ}

private theorem even_poly (hk : 3 ≤ k) :
    120/119 * (k:ℝ) * ((k:ℝ)-3+((k:ℝ)-1)/60) <
      (if k = 3 then (0.6:ℝ) else 0.652) * 2^(k-1) := by
  by_cases hk' : k < 5
  · interval_cases k <;> norm_num
  rw [ite_eq_right (show k ≠ 3 by omega)]
  have h : 5 ≤ k := by omega
  induction k,h using Nat.le_induction with
  | base => norm_num
  | succ k h ih =>
    have h5 : 5 ≤ (k:ℝ) := by exact_mod_cast h
    have hs : (0:ℝ) ≤ k-5 := sub_nonneg.mpr h5
    rw [Nat.cast_succ, Nat.add_sub_cancel, show (2:ℝ)^k = 2^(k-1)*2 by
      rw [← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ k)]]
    linarith only [ih (by omega) (by omega), hs, sq_nonneg ((k:ℝ)-5)]

private theorem odd_poly (hk : 3 ≤ k) :
    (k:ℝ) * (2*((k:ℝ)-3)+((k:ℝ)-1)*((k:ℝ)-2)/30) <
      1.38 * 2^(k-1) := by
  by_cases hk' : k < 5
  · interval_cases k <;> norm_num
  have h : 5 ≤ k := by omega
  induction k,h using Nat.le_induction with
  | base => norm_num
  | succ k h ih =>
    have h5 : 5 ≤ (k:ℝ) := by exact_mod_cast h
    have hs : (0:ℝ) ≤ k-5 := sub_nonneg.mpr h5
    rw [Nat.cast_succ, Nat.add_sub_cancel, show (2:ℝ)^k = 2^(k-1)*2 by
      rw [← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ k)]]
    linarith only [ih (by omega) (by omega), hs, sq_nonneg ((k:ℝ)-5), pow_nonneg hs 3]

theorem bin_H_scale (hm : 60 ≤ m) (hk : 2 ≤ k) (hkn : k ≤ 2*m+1) :
    (2*(m:ℝ)+1) / N (2*m+1) k * N m (k-2) ≤
    (k:ℝ)*((k:ℝ)-1)/(30*2^(k-1)) := by
  refine (bin_H_odd hm hk hkn).trans_eq ?_
  rw [show (2:ℝ)^(k-1) = 2^(k-2)*2 by
    rw [← pow_succ, show k-2+1 = k-1 by omega]]
  ring

theorem gapEven_lt (hm : 60 ≤ m) (hk : 2 ≤ k) (hkn : k ≤ 2*m) :
    2*(m:ℝ) / N (2*m) k * gapEven m k <
    if k = 2 then 0 else if k = 3 then 0.6 else 0.652 := by
  have hmr : 60 ≤ (m:ℝ) := by exact_mod_cast hm
  have hmp : 0 < (m:ℝ) := by linarith
  have hn := bin_pos hkn
  rw [gapEven_formula hm hk]
  split
  next h =>
    subst k
    apply mul_neg_of_pos_of_neg (by positivity)
    apply mul_neg_of_neg_of_pos _ (bin_pos (by omega))
    norm_num
    field_simp
    linarith
  next h =>
    have hk' : 3 ≤ k := by omega
    have hkr : 3 ≤ (k:ℝ) := by exact_mod_cast hk'
    have hcoeff : (k:ℝ)-3+((k:ℝ)-1)/m ≤ (k:ℝ)-3+((k:ℝ)-1)/60 :=
      add_le_add_right (div_le_div_of_nonneg_left (by linarith) (by norm_num) hmr) _
    rw [← mul_assoc, mul_right_comm]
    refine lt_of_le_of_lt (mul_le_mul (bin_P_even hm hk hkn) hcoeff
        (by exact add_nonneg (by linarith) (div_nonneg (by linarith) hmp.le))
        (by positivity)) ?_
    rw [div_mul_eq_mul_div]
    exact (div_lt_iff₀ (by positivity : 0 < (2:ℝ)^(k-1))).mpr (even_poly hk')

theorem gapOdd_lt (hm : 60 ≤ m) (hk : 2 ≤ k) (hkn : k ≤ 2*m+1) :
    (2*(m:ℝ)+1) / N (2*m+1) k * gapOdd m k <
    if k = 2 then -1.98 else 1.38 := by
  have hmr : 60 ≤ (m:ℝ) := by exact_mod_cast hm
  have hmp : 0 < (m:ℝ) := by linarith
  have hn := bin_pos hkn
  rw [gapOdd_formula hm hk]
  split
  next h =>
    subst k
    have he := bin_diag (2*m) 1
    have h₂ : N (2*m+1) 2 = (2*(m:ℝ)+1)*(m:ℝ) := by
      norm_num [N] at he ⊢
      linarith only [he]
    rw [h₂]
    norm_num [N]
    field_simp
    linarith
  next h =>
    have hk' : 3 ≤ k := by omega
    have hkr : 3 ≤ (k:ℝ) := by exact_mod_cast hk'
    have hcoeff : 2*(k:ℝ)-6+2*((k:ℝ)-1)/m ≤ 2*(k:ℝ)-6+2*((k:ℝ)-1)/60 :=
      add_le_add_right (div_le_div_of_nonneg_left (by linarith) (by norm_num) hmr) _
    have hcoeff₀ : 0 ≤ 2*(k:ℝ)-6+2*((k:ℝ)-1)/m :=
      add_nonneg (by linarith) (div_nonneg (by linarith) hmp.le)
    have hP := mul_le_mul (bin_P_odd hm (by omega : 1 ≤ k) hkn) hcoeff hcoeff₀ (by positivity)
    have hH := mul_le_mul_of_nonneg_right (bin_H_scale hm hk hkn)
      (show 0 ≤ (k:ℝ)-3 by linarith)
    refine lt_of_le_of_lt (b := (k:ℝ) / 2^(k-1) * (2*(k:ℝ)-6+2*((k:ℝ)-1)/60) +
        (k:ℝ)*((k:ℝ)-1)/(30*2^(k-1)) * ((k:ℝ)-3)) ?_ ?_
    · linarith only [hP, hH]
    calc
      _ = (k:ℝ) * (2*((k:ℝ)-3)+((k:ℝ)-1)*((k:ℝ)-2)/30) / 2^(k-1) := by ring
      _ < _ := (div_lt_iff₀ (by positivity : 0 < (2:ℝ)^(k-1))).mpr (odd_poly hk')

end Six
