module

public import Six.LargeCore
public import Six.LossBounds

/-!
Comparison of the two remaining shapes in the entire infinite range.
The signs follow from separated intervals for the all-set gain B and
disconnected-set gain J. In the odd case these intervals switch order at eight.
-/
@[expose] public section
noncomputable section
namespace Six
open SimpleGraph CS

variable {n m k : ℕ} {c d : Fin n → Fin 2}

private theorem even_margin (hk : 2 ≤ k) :
    (if k = 2 then 0 else if k = 3 then 0.6 else 0.652) ≤ 0.983 - 1.02/(k:ℝ) := by
  by_cases hk' : k ≤ 3
  · interval_cases k <;> norm_num
  have h4 : 4 ≤ (k:ℝ) := by exact_mod_cast (show 4 ≤ k by omega)
  rw [ite_eq_right (by omega : k ≠ 2), ite_eq_right (by omega : k ≠ 3)]
  linarith only [div_le_div_of_nonneg_left (by norm_num : (0:ℝ) ≤ 1.02)
    (by norm_num : (0:ℝ) < 4) h4]

theorem large_even_compare (hn : 120 ≤ n) (hk : 2 ≤ k) (hkn : k ≤ n)
    (hc : part c 0 = n/2) (hd : part d 0 = n/2-1)
    (x y : Fin n) (hx : c x = 0) (hy : c y = 1) (he : n % 2 = 0) :
    f (cut c x y) k < f (multi d) k := by
  have hl := loss_cut hx hy hk hkn
  rw [hc, show n-n/2 = n/2 by omega] at hl
  have h₀ : loss (multi c) k ≤ loss (cut c x y) k := by
    apply sub_nonneg.mp
    apply nonneg_of_mul_nonneg_right _ (bin_pos hkn)
    rw [hl]
    exact sub_nonneg.mpr (loss_even (by omega : 60 ≤ n/2) hk)
  have h₁ := (large_even_loss hn hk hkn hc hd he).trans_le (even_margin hk)
  have h₂ := u_even hn hk hkn hc hd x y hx hy he
  have h₃ := mul_le_mul_of_nonneg_left h₀ (Nat.cast_nonneg (α:=ℝ) n)
  unfold loss at h₁ h₃
  apply lt_of_mul_lt_mul_left _ (Nat.cast_nonneg (α:=ℝ) n)
  linarith only [h₁,h₂,h₃]

private theorem odd_lower (hm : 60 ≤ m) (hk : 2 ≤ k) (hk7 : k ≤ 7) :
    2.43 < (2*(m:ℝ)+1)/N (2*m+1) k * k *
      (lossNew m (m+1) k - lossOld m (m+1) k - gapOdd m k) := by
  apply J_lower hm hk hk7
  have hx : 0 ≤ ((k:ℝ)-2)/m*N m (k-2) :=
    mul_nonneg (div_nonneg (sub_nonneg.mpr (by exact_mod_cast hk)) (by positivity))
      (bin_nonneg m (k-2))
  linarith only [bin_cancellation hm hk,loss_old_upper hm hk,loss_new_lower hm hk,hx]

private theorem odd_upper (hm : 60 ≤ m) (hk : 8 ≤ k) (hkn : k ≤ 2*m+1) :
    (2*(m:ℝ)+1)/N (2*m+1) k * k *
      (lossNew m (m+1) k - lossOld m (m+1) k - gapOdd m k) < 1.895 := by
  apply J_upper hm hk hkn
  have hk' : 2 ≤ k := by omega
  linarith only [bin_cancellation hm hk',loss_old_lower hm hk',loss_new_upper hm hk']

theorem large_odd_compare (hn : 120 ≤ n) (hk : 2 ≤ k) (hkn : k ≤ n)
    (hc : part c 0 = n/2) (hd : part d 0 = n/2-1)
    (x y : Fin n) (hx : c x = 0) (hy : c y = 1) (ho : n % 2 = 1) :
    (k ≤ 7 → f (cut c x y) k < f (multi d) k) ∧
    (8 ≤ k → f (multi d) k < f (cut c x y) k) := by
  have hl := loss_cut hx hy hk hkn
  rw [hc, show n-n/2 = n/2+1 by omega] at hl
  have hm : 60 ≤ n/2 := by omega
  have hj : (n:ℝ)*k*(loss (cut c x y) k - loss (multi d) k) =
      (2*((n/2:ℕ):ℝ)+1)/N (2*(n/2)+1) k * k *
      (lossNew (n/2) (n/2+1) k - lossOld (n/2) (n/2+1) k - gapOdd (n/2) k) := by
    rw [show 2*((n/2:ℕ):ℝ)+1 = (n:ℝ) by exact_mod_cast (show 2*(n/2)+1=n by omega),
      show 2*(n/2)+1 = n by omega, ← hl, ← large_odd_id hn hk hkn hc hd ho]
    have hp := bin_pos hkn
    field_simp
    ring
  obtain ⟨hlow,hhigh⟩ := u_odd hn hk hkn hc hd x y hx hy ho
  have hp : (0:ℝ) ≤ (n:ℝ)*k := by positivity
  constructor
  · intro hk7
    have hu := (odd_lower hm hk hk7).trans_eq hj.symm
    unfold loss at hu
    apply lt_of_mul_lt_mul_left _ hp
    linarith only [hu,hhigh]
  · intro hk8
    have hu := hj.trans_lt (odd_upper hm hk8 (by omega))
    unfold loss at hu
    apply lt_of_mul_lt_mul_left _ hp
    linarith only [hu,hlow]

theorem large_criteria {n k : ℕ} (hn : 120 ≤ n) (hk : 2 ≤ k) (hkn : k ≤ n)
    {c d : Fin n → Fin 2} (hc : part c 0 = n/2) (hd : part d 0 = n/2-1)
    (x y : Fin n) (hx : c x = 0) (hy : c y = 1) : Criteria k c d x y := by
  have hfar := large_far hn hk hkn hc hd
  have hw : moveWins n k ↔ n%2=0 ∨ k ≤ 7 := by
    simp [moveWins,show ¬ n < 11 by omega,show ¬ n < 21 by omega,show ¬ n < 53 by omega]
  refine ⟨hfar,fun _ _ => hfar.trans_le (large_b1_le_b0 hn k),?_,?_,by omega,by omega⟩
  · intro _ h
    by_cases he : n%2=0
    · exact large_even_compare hn hk hkn hc hd x y hx hy he
    exact (large_odd_compare hn hk hkn hc hd x y hx hy (by omega)).1
      ((hw.mp h).resolve_left he)
  · intro h
    rw [hw] at h
    exact (large_odd_compare hn hk hkn hc hd x y hx hy (by omega)).2 (by omega)

end Six
