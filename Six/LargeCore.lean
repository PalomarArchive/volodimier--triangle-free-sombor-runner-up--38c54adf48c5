module

public import Six.Criteria
public import Six.Bin
public import Six.Loss
public import Six.Mom

/-!
For n ≥ 120 the nearer unbalanced complete bipartite graph alone beats
both general exclusion bounds, for every k.
-/
@[expose] public section
noncomputable section
namespace Six
open SimpleGraph CS

variable {n k : ℕ} {c d : Fin n → Fin 2}

theorem large_b1_le_b0 (hn : 120 ≤ n) (k : ℕ) : b1 n k ≤ b0 n k := by
  have hn' : 120 ≤ (n:ℝ) := by exact_mod_cast hn
  have hm' : 60 ≤ ((n/2:ℕ):ℝ) := by exact_mod_cast (show 60 ≤ n/2 by omega)
  have hlo : h1 n ≤ h0 n := by unfold h1 h0; split <;> linarith
  unfold b1 b0
  split
  · exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hlo (by positivity))
      (by linarith)
  have he : h0 n ≤ edges (turanGraph n 2) := by
    rw [red_turan_product,h0]
    nlinarith only [sq_nonneg (((n/2:ℕ):ℝ) - 1/2), mul_nonneg
      (Nat.cast_nonneg (α:=ℝ) (n/2)) (Nat.cast_nonneg (α:=ℝ) (n%2))]
  linarith only [hlo, div_nonneg (sub_nonneg.mpr he) (Nat.cast_nonneg (α:=ℝ) n)]

theorem large_even_loss (hn : 120 ≤ n) (hk : 2 ≤ k) (hkn : k ≤ n)
    (hc : part c 0 = n/2) (hd : part d 0 = n/2-1) (he : n % 2 = 0) :
    (n:ℝ)*(loss (multi d) k - loss (multi c) k) <
      if k = 2 then 0 else if k = 3 then 0.6 else 0.652 := by
  have hm : 60 ≤ n/2 := by omega
  have hl : N n k * (loss (multi d) k - loss (multi c) k) = gapEven (n/2) k := by
    rw [mul_sub, loss_multi d hk hkn, loss_multi c hk hkn, hd, hc,
      show n - (n/2-1) = n/2+1 by omega, show n - n/2 = n/2 by omega,
      Nat.cast_add, Nat.cast_one, Nat.cast_sub (show 1 ≤ n/2 by omega), Nat.cast_one]
    rfl
  have h := gapEven_lt hm hk (by omega)
  rw [show 2*((n/2:ℕ):ℝ) = (n:ℝ) by exact_mod_cast (show 2*(n/2)=n by omega),
    show 2*(n/2) = n by omega, ← hl, ← mul_assoc, div_mul_cancel₀ _ (bin_pos hkn).ne'] at h
  exact h

theorem large_odd_id (hn : 120 ≤ n) (hk : 2 ≤ k) (hkn : k ≤ n)
    (hc : part c 0 = n/2) (hd : part d 0 = n/2-1) (ho : n % 2 = 1) :
    N n k * (loss (multi d) k - loss (multi c) k) = gapOdd (n/2) k := by
  rw [mul_sub, loss_multi d hk hkn, loss_multi c hk hkn, hd, hc,
    show n - (n/2-1) = n/2+2 by omega, show n - n/2 = n/2+1 by omega,
    Nat.cast_add, Nat.cast_ofNat, Nat.cast_sub (show 1 ≤ n/2 by omega), Nat.cast_one,
    Nat.cast_add, Nat.cast_one]
  rfl

theorem large_odd_loss (hn : 120 ≤ n) (hk : 2 ≤ k) (hkn : k ≤ n)
    (hc : part c 0 = n/2) (hd : part d 0 = n/2-1) (ho : n % 2 = 1) :
    (n:ℝ)*(loss (multi d) k - loss (multi c) k) <
      if k = 2 then -1.98 else 1.38 := by
  have hl := large_odd_id hn hk hkn hc hd ho
  have h := gapOdd_lt (show 60 ≤ n/2 by omega) hk (by omega)
  rw [show 2*((n/2:ℕ):ℝ)+1 = (n:ℝ) by exact_mod_cast (show 2*(n/2)+1=n by omega),
    show 2*(n/2)+1 = n by omega, ← hl, ← mul_assoc, div_mul_cancel₀ _ (bin_pos hkn).ne'] at h
  exact h

theorem large_far (hn : 120 ≤ n) (hk : 2 ≤ k) (hkn : k ≤ n)
    (hc : part c 0 = n/2) (hd : part d 0 = n/2-1) :
    (n:ℝ)*(f (multi c) k - f (multi d) k) < b1 n k := by
  have hn' : 120 ≤ (n:ℝ) := by exact_mod_cast hn
  have hu := u_move (by omega) hk hkn hc hd
  have hdpos : 0 < 2*((n:ℝ)-1) := by linarith
  have hl : (n:ℝ)*(f (multi c) k - f (multi d) k) =
      (n:ℝ)*(u (multi c) k - u (multi d) k) +
      (n:ℝ)*(loss (multi d) k - loss (multi c) k) := by unfold loss; ring
  rw [hl,b1,h1]
  by_cases he : n%2 = 0
  · rw [ite_eq_left he] at hu ⊢
    refine lt_of_lt_of_le (add_lt_add_of_le_of_lt hu (large_even_loss hn hk hkn hc hd he)) ?_
    split
    · exact (le_div_iff₀ hdpos).mpr (by linarith)
    split <;> norm_num
  · rw [ite_eq_right he] at hu ⊢
    refine lt_of_lt_of_le (add_lt_add_of_le_of_lt hu (large_odd_loss hn hk hkn hc hd (by omega))) ?_
    split
    · exact (le_div_iff₀ hdpos).mpr (by linarith)
    norm_num

end Six
