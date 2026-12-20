module
public import Six.LossFastDefs
public import Six.FiniteFormsFast
public import Six.Loss
@[expose] public section
noncomputable section
namespace Six
open Finset SimpleGraph CS
variable {n a b k : ℕ} {c : Fin n → Fin 2} {x y : Fin n}

theorem lossN_full (c : Fin n → Fin 2) (hk : 2 ≤ k) (hkn : k ≤ n) :
    let a := part c 0
    let b := n-a
    (lossN a b k false false:ℝ) ≤ digits * (N n k * loss (multi c) k) ∧
    (digits:ℝ) * (N n k * loss (multi c) k) ≤ lossN a b k false true := by
  simp only [lossN,fullLossN,Bool.false_eq_true,ite_false]
  rw [loss_multi c hk hkn,quickC_eq,quickC_eq,Nat.cast_mul,mul_comm _ (digits:ℝ),
    Nat.cast_add,Nat.cast_mul,Nat.cast_mul]
  exact ⟨le_rfl,le_rfl⟩

private def sideLoss (a b k : ℕ) : ℝ :=
  (b:ℝ)*N a k - N (a-1) (k-1)*lossDecrease b k

private theorem side_loss_split (ha : 1 ≤ a) (hb : 1 ≤ b) (hk : 2 ≤ k) :
    sideLoss a b k = (b:ℝ) * N (a-1) k + N (a-1) (k-1) *
      Real.sqrt (((((k-1)*b^2 + (b-1)^2) : ℕ) : ℝ)/k) := by
  have he : N a k = N (a-1) k + N (a-1) (k-1) := by
    unfold N
    rw [← Nat.cast_add,add_comm ((a-1).choose k),← Nat.choose_succ_left _ _ (by omega : 0 < k),
      Nat.sub_add_cancel ha]
  have hk' : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  have he' : ((b:ℝ)^2 - (2*b-1)/k) = (((((k-1)*b^2 + (b-1)^2) : ℕ) : ℝ)/k) := by
    rw [Nat.cast_add,Nat.cast_mul,Nat.cast_pow,Nat.cast_pow,
      Nat.cast_sub hb,Nat.cast_sub (show 1 ≤ k by omega),Nat.cast_one]
    field_simp
    ring
  unfold sideLoss lossDecrease
  rw [he,he']
  ring

private theorem side_loss_bounds (ha : 1 ≤ a) (hb : 1 ≤ b) (hk : 2 ≤ k) :
    (sideLossN a b k false:ℝ) ≤ digits * sideLoss a b k ∧
    (digits:ℝ) * sideLoss a b k ≤ sideLossN a b k true := by
  obtain ⟨hl,hu⟩ := rootN_bounds ((k-1)*b^2 + (b-1)^2) k (min a b) (by omega)
  rw [side_loss_split ha hb hk]
  unfold sideLossN
  simp only [quickC_eq, Nat.cast_add, Nat.cast_mul, N]
  have hll := mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg ((a-1).choose (k-1)) (α:=ℝ))
  have huu := mul_le_mul_of_nonneg_left hu (Nat.cast_nonneg ((a-1).choose (k-1)) (α:=ℝ))
  simp only [Nat.cast_add,Nat.cast_mul] at hll huu
  constructor <;> linarith only [hll,huu]

private theorem both_loss_bounds (ha : 1 ≤ a) (hb : 1 ≤ b) (hk : 2 ≤ k) :
    (bothLossN a b k false:ℝ) ≤ digits * lossRMS b a k ∧
    (digits:ℝ) * lossRMS b a k ≤ bothLossN a b k true := by
  have h := rootN_bounds ((b-1)^2 + (a-1)^2 + (k-2)*b^2) k (min a b) (by omega)
  simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_pow,Nat.cast_sub ha,Nat.cast_sub hb,Nat.cast_sub hk,
    Nat.cast_ofNat,Nat.cast_one] at h
  exact h

private theorem total_loss_bounds (ha : 1 ≤ a) (hb : 1 ≤ b) (hk : 2 ≤ k) :
    (cutLossN a b k false:ℝ) ≤ digits * (sideLoss a b k + sideLoss b a k + lossNew a b k) ∧
    (digits:ℝ) * (sideLoss a b k + sideLoss b a k + lossNew a b k) ≤ cutLossN a b k true := by
  obtain ⟨hl,hu⟩ := side_loss_bounds ha hb hk
  obtain ⟨hl',hu'⟩ := side_loss_bounds hb ha hk
  obtain ⟨bl,bu⟩ := both_loss_bounds ha hb hk
  obtain ⟨bl',bu'⟩ := both_loss_bounds hb ha hk
  unfold cutLossN lossNew
  rw [mul_add,mul_add,Nat.cast_add,Nat.cast_add,Nat.cast_add,Nat.cast_add]
  constructor
  · apply add_le_add (add_le_add hl hl')
    by_cases h : k = 2
    · subst k
      simp only [ite_true,Nat.cast_ofNat] at bl ⊢
      exact bl
    · rw [ite_eq_right h,ite_eq_right h,Nat.cast_add,Nat.cast_mul,Nat.cast_mul,quickC_eq,quickC_eq,
        mul_add,mul_left_comm (digits:ℝ),mul_left_comm (digits:ℝ)]
      exact add_le_add (mul_le_mul_of_nonneg_left bl (Nat.cast_nonneg _))
        (mul_le_mul_of_nonneg_left bl' (Nat.cast_nonneg _))
  · apply add_le_add (add_le_add hu hu')
    by_cases h : k = 2
    · subst k
      simp only [ite_true,Nat.cast_ofNat] at bu ⊢
      exact bu
    · rw [ite_eq_right h,ite_eq_right h,Nat.cast_add,Nat.cast_mul,Nat.cast_mul,quickC_eq,quickC_eq,
        mul_add,mul_left_comm (digits:ℝ),mul_left_comm (digits:ℝ)]
      exact add_le_add (mul_le_mul_of_nonneg_left bu (Nat.cast_nonneg _))
        (mul_le_mul_of_nonneg_left bu' (Nat.cast_nonneg _))

theorem lossN_cut (hx : c x = 0) (hy : c y = 1) (hk : 2 ≤ k) (hkn : k ≤ n) :
    let a := part c 0
    let b := n-a
    (lossN a b k true false:ℝ) ≤ digits * (N n k * loss (cut c x y) k) ∧
    (digits:ℝ) * (N n k * loss (cut c x y) k) ≤ lossN a b k true true := by
  have ha : 1 ≤ part c 0 := card_pos.mpr ⟨x,mem_filter.mpr ⟨mem_univ _,hx⟩⟩
  have hb : 1 ≤ part c 1 := card_pos.mpr ⟨y,mem_filter.mpr ⟨mem_univ _,hy⟩⟩
  have hs := CS.sum_part c
  rw [show (univ : Finset (Fin 2)) = {0,1} by decide, sum_pair (by decide : (0:Fin 2) ≠ 1),
    Fintype.card_fin] at hs
  have he : N n k * loss (cut c x y) k =
      sideLoss (part c 0) (n-part c 0) k + sideLoss (n-part c 0) (part c 0) k +
      lossNew (part c 0) (n-part c 0) k := by
    have hc := loss_cut hx hy hk hkn
    rw [mul_sub,loss_multi _ hk hkn] at hc
    unfold lossOld at hc
    unfold sideLoss
    linarith only [hc]
  rw [he]
  exact total_loss_bounds ha (by omega) hk

end Six
