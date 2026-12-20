module

public import Six.BinGap

/-!
The switch at eight. For eight vertices chosen the loss on already disconnected
sets matters. For every larger group, its sign alone suffices.
-/
@[expose] public section
noncomputable section
namespace Six
open CS

variable {m k : ℕ}

private def corr (k : ℕ) : ℝ := if k = 8 then (119/120)/8*(2-7/60) else 0

private theorem corr_le (hm : 60 ≤ m) (hk : 8 ≤ k) (hkn : k ≤ 2*m+1) :
    corr k ≤ (1-1/(2*(m:ℝ)))/k*(2-((k:ℝ)-1)/m) := by
  have hmr : 60 ≤ (m:ℝ) := by exact_mod_cast hm
  have hmp : (0:ℝ) < m := by linarith
  have h₁ : 119/120 ≤ 1-1/(2*(m:ℝ)) := by
    field_simp
    linarith
  unfold corr
  split
  next h =>
    subst k
    rw [Nat.cast_ofNat, show (8:ℝ)-1 = 7 by norm_num]
    apply mul_le_mul (div_le_div_of_nonneg_right h₁ (by norm_num)) _ (by norm_num)
      (div_nonneg (by linarith) (by norm_num))
    exact sub_le_sub_left (div_le_div_of_nonneg_left (by norm_num) (by norm_num) hmr) _
  next =>
    have hkn' : (k:ℝ) ≤ 2*(m:ℝ)+1 := by exact_mod_cast hkn
    refine mul_nonneg (div_nonneg (by linarith) (by positivity)) ?_
    exact sub_nonneg.mpr ((div_le_iff₀ hmp).mpr (by linarith))

private theorem J_upper_poly (hk : 8 ≤ k) :
    (k:ℝ)^2 * (4 - corr k + ((k:ℝ)-2)*((k:ℝ)-1)/1800) < 1.895 * 2^(k-1) := by
  by_cases hk' : k = 8
  · subst k
    norm_num [corr]
  rw [corr, ite_eq_right hk']
  have h : 9 ≤ k := by omega
  clear hk hk'
  induction k,h using Nat.le_induction with
  | base => norm_num
  | succ k h ih =>
    have h9 : 9 ≤ (k:ℝ) := by exact_mod_cast h
    have hs : (0:ℝ) ≤ k-9 := sub_nonneg.mpr h9
    rw [Nat.cast_succ, Nat.add_sub_cancel, show (2:ℝ)^k = 2^(k-1)*2 by
      rw [← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ k)]]
    linarith only [ih, hs, sq_nonneg ((k:ℝ)-9), pow_nonneg hs 3, pow_nonneg hs 4]

theorem J_upper (hm : 60 ≤ m) (hk : 8 ≤ k) (hkn : k ≤ 2*m+1) {z : ℝ}
    (hz : z ≤ 4*N m (k-1) + ((k:ℝ)-2)/m*N m (k-2) -
      (1-1/(2*(m:ℝ)))/k*(2-((k:ℝ)-1)/m)*N m (k-1)) :
    (2*(m:ℝ)+1)/N (2*m+1) k * k * z < 1.895 := by
  have hmr : 60 ≤ (m:ℝ) := by exact_mod_cast hm
  have hkr : 8 ≤ (k:ℝ) := by exact_mod_cast hk
  have hn := bin_pos hkn
  have hc : 0 ≤ 4 - corr k := by unfold corr; split <;> norm_num
  have hch : ((k:ℝ)-2)/m ≤ ((k:ℝ)-2)/60 :=
    div_le_div_of_nonneg_left (by linarith) (by norm_num) hmr
  have hz' : z ≤ (4-corr k)*N m (k-1) + ((k:ℝ)-2)/60*N m (k-2) := by
    linarith only [hz, mul_le_mul_of_nonneg_right hch (bin_nonneg m (k-2)),
      mul_le_mul_of_nonneg_right (corr_le hm hk hkn) (bin_nonneg m (k-1))]
  have hP := mul_le_mul_of_nonneg_right (bin_P_odd hm (by omega) hkn) hc
  have hH := mul_le_mul_of_nonneg_right (bin_H_scale hm (by omega) hkn)
    (show (0:ℝ) ≤ ((k:ℝ)-2)/60 by linarith)
  refine lt_of_le_of_lt (b := (k:ℝ)^2 * (4 - corr k + ((k:ℝ)-2)*((k:ℝ)-1)/1800) /
    2^(k-1)) ?_ ((div_lt_iff₀ (by positivity)).mpr (J_upper_poly hk))
  linear_combination ((2*(m:ℝ)+1)/N (2*m+1) k*k) * hz' +
    (k:ℝ) * hP + (k:ℝ) * hH

private def lowerCoeff (k : ℕ) : ℝ :=
  4-2/(k:ℝ)-4*((k:ℝ)-1)/55/k - (if k = 2 then 61/60 else 0)

private theorem J_lower_poly (hk : 2 ≤ k) (hk7 : k ≤ 7) :
    0 ≤ lowerCoeff k ∧ 2.43 < (1-((k:ℝ)-1)*((k:ℝ)-2)/230) * k / 2^(k-1) * k *
      lowerCoeff k := by
  interval_cases k <;> norm_num [lowerCoeff]

private theorem lower_bound (hm : 60 ≤ m) (hk : 2 ≤ k) (hk7 : k ≤ 7) :
    N m (k-1) * lowerCoeff k ≤ 4*N m (k-1) - 2*N m (k-1)/k - 4*N m (k-2)/k -
      (if k = 2 then (m:ℝ)+1 else 0) := by
  have hmr : 60 ≤ (m:ℝ) := by exact_mod_cast hm
  have hkr : (k:ℝ) ≤ 7 := by exact_mod_cast hk7
  have hH : N m (k-2) ≤ ((k:ℝ)-1)/55 * N m (k-1) := by
    linarith only [bin_mph (m:=m) hk, mul_le_mul_of_nonneg_right
      (show (55:ℝ) ≤ (m:ℝ)+2-k by linarith) (bin_nonneg m (k-2))]
  have hη : (if k = 2 then (m:ℝ)+1 else 0) ≤
      (if k = 2 then 61/60 else 0) * N m (k-1) := by
    by_cases h : k = 2
    · subst k
      norm_num [N]
      linarith
    simp [h]
  unfold lowerCoeff
  linear_combination 4/(k:ℝ) * hH + hη

theorem J_lower (hm : 60 ≤ m) (hk : 2 ≤ k) (hk7 : k ≤ 7) {z : ℝ}
    (hz : 4*N m (k-1) - 2*N m (k-1)/k - 4*N m (k-2)/k -
      (if k = 2 then (m:ℝ)+1 else 0) ≤ z) :
    2.43 < (2*(m:ℝ)+1)/N (2*m+1) k * k * z := by
  have hn := bin_pos (by omega : k ≤ 2*m+1)
  have hlo := (lower_bound hm hk hk7).trans hz
  obtain ⟨hc, h⟩ := J_lower_poly hk hk7
  refine lt_of_lt_of_le h ?_
  linear_combination ((k:ℝ)*lowerCoeff k) * bin_P_low hm hk hk7 +
    ((2*(m:ℝ)+1)/N (2*m+1) k*k) * hlo

end Six
