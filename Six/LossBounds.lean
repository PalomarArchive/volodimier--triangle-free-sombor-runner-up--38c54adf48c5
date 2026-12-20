module
public import Six.LossDefs
public import Six.BinBasic
@[expose] public section
noncomputable section
namespace Six
open CS

variable {m k : ℕ}

private theorem decrease_bounds {d m k : ℝ} (hm : 1 ≤ m) (hd : m ≤ d) (hk : 2 ≤ k) :
    0 ≤ lossDecrease d k ∧ (1-1/(2*m))/k ≤ lossDecrease d k ∧ lossDecrease d k ≤ 1/k := by
  have hp : 0 < k := by linarith
  have hmp : 0 < m := by linarith
  have hdp : 0 < d := by linarith
  unfold lossDecrease
  refine ⟨sub_nonneg.mpr ((Real.sqrt_le_left hdp.le).mpr
    (sub_le_self _ (div_nonneg (by linarith) hp.le))),?_,?_⟩
  · have hdm := one_div_le_one_div_of_le (by positivity : 0 < 2*m)
      (by linarith : 2*m ≤ 2*d)
    refine (div_le_div_of_nonneg_right (sub_le_sub_left hdm 1) hp.le).trans ?_
    rw [le_sub_comm,Real.sqrt_le_iff]
    constructor
    · rw [sub_nonneg,div_le_iff₀ hp]
      have h := mul_le_mul (show 1 ≤ d by linarith) hk (by norm_num) hdp.le
      linarith only [h,show 0 ≤ 1/(2*d) by positivity]
    · have he : (d - (1-1/(2*d))/k)^2 - (d^2 - (2*d-1)/k) = ((1-1/(2*d))/k)^2 := by
        field_simp
        ring
      exact sub_nonneg.mp (he.symm ▸ sq_nonneg _)
  · rw [sub_le_comm]
    apply Real.le_sqrt_of_sq_le
    field_simp
    linarith only [hk]

private theorem choose_le (m k : ℕ) : N (m-1) k ≤ N m k := by
  unfold N
  exact_mod_cast Nat.choose_le_choose k (Nat.sub_le m 1)

theorem loss_old_nonneg (hm : 60 ≤ m) (hk : 2 ≤ k) : 0 ≤ lossOld m (m+1) k := by
  have hm' : (1:ℝ) ≤ m := by exact_mod_cast (show 1 ≤ m by omega)
  have hk' : (2:ℝ) ≤ k := by exact_mod_cast hk
  unfold lossOld
  rw [Nat.cast_add,Nat.cast_one]
  exact add_nonneg
    (mul_nonneg (bin_nonneg _ _) (decrease_bounds hm' (le_add_of_nonneg_right zero_le_one) hk').1)
    (mul_nonneg (bin_nonneg _ _) (decrease_bounds hm' le_rfl hk').1)

theorem loss_old_lower (hm : 60 ≤ m) (hk : 2 ≤ k) :
    (1-1/(2*(m:ℝ)))/k*(2-((k:ℝ)-1)/m)*N m (k-1) ≤ lossOld m (m+1) k := by
  have hm' : (1:ℝ) ≤ m := by exact_mod_cast (show 1 ≤ m by omega)
  have hk' : (2:ℝ) ≤ k := by exact_mod_cast hk
  have hm0 : 0 < (m:ℝ) := by linarith
  have h := bin_step (i:=k-1) (show 1 ≤ m by omega)
  rw [Nat.cast_sub (show 1 ≤ k by omega),Nat.cast_one] at h
  have he : (2-((k:ℝ)-1)/m)*N m (k-1) = N (m-1) (k-1) + N m (k-1) := by
    field_simp
    linarith only [h]
  rw [mul_assoc,he,mul_add,mul_comm _ (N (m-1) _), mul_comm _ (N m _)]
  unfold lossOld
  rw [Nat.cast_add,Nat.cast_one,Nat.add_sub_cancel]
  exact add_le_add
    (mul_le_mul_of_nonneg_left (decrease_bounds hm' (le_add_of_nonneg_right zero_le_one) hk').2.1
      (bin_nonneg _ _))
    (mul_le_mul_of_nonneg_left (decrease_bounds hm' le_rfl hk').2.1 (bin_nonneg _ _))

theorem loss_old_upper (hm : 60 ≤ m) (hk : 2 ≤ k) :
    lossOld m (m+1) k ≤ 2*N m (k-1)/k := by
  have hm' : (1:ℝ) ≤ m := by exact_mod_cast (show 1 ≤ m by omega)
  have hk' : (2:ℝ) ≤ k := by exact_mod_cast hk
  have h₁ := mul_le_mul_of_nonneg_left
    (decrease_bounds hm' (le_add_of_nonneg_right zero_le_one) hk').2.2 (bin_nonneg (m-1) (k-1))
  have h₂ := mul_le_mul_of_nonneg_left
    (decrease_bounds hm' le_rfl hk').2.2 (bin_nonneg m (k-1))
  have h₃ := mul_le_mul_of_nonneg_right (choose_le m (k-1)) (by positivity : 0 ≤ 1/(k:ℝ))
  unfold lossOld
  rw [Nat.cast_add,Nat.cast_one,Nat.add_sub_cancel]
  simp only [div_eq_mul_inv] at h₁ h₂ h₃ ⊢
  linarith only [h₁,h₂,h₃]

private theorem odd_rms {m k : ℝ} (hm : 1 ≤ m) (hk : 2 ≤ k) :
    (m+1-3/k ≤ lossRMS (m+1) m k ∧ lossRMS (m+1) m k ≤ m+1) ∧
    (m-1/k ≤ lossRMS m (m+1) k ∧ lossRMS m (m+1) k ≤ m) := by
  have hp : 0 < k := by linarith
  unfold lossRMS
  refine ⟨⟨Real.le_sqrt_of_sq_le ?_,(Real.sqrt_le_left (by linarith)).mpr ?_⟩,
    ⟨Real.le_sqrt_of_sq_le ?_,(Real.sqrt_le_left (by linarith)).mpr ?_⟩⟩
  · field_simp
    linarith only [hk]
  · field_simp
    linarith only [hm]
  · field_simp
    linarith only [hk]
  · field_simp
    linarith only [hm]

theorem loss_new_upper (hm : 60 ≤ m) (hk : 2 ≤ k) :
    lossNew m (m+1) k ≤ ((m:ℝ)+1)*N (m-1) (k-2)+(m:ℝ)*N m (k-2) := by
  have hm' : (1:ℝ) ≤ m := by exact_mod_cast (show 1 ≤ m by omega)
  have hk' : (2:ℝ) ≤ k := by exact_mod_cast hk
  obtain ⟨⟨_,h₁⟩,⟨_,h₂⟩⟩ := odd_rms hm' hk'
  unfold lossNew
  split
  · next he =>
      subst k
      norm_num [N] at h₁ ⊢
      linarith only [h₁,hm']
  · rw [Nat.cast_add,Nat.cast_one,Nat.add_sub_cancel,mul_comm ((m:ℝ)+1),mul_comm (m:ℝ)]
    exact add_le_add (mul_le_mul_of_nonneg_left h₁ (bin_nonneg _ _))
      (mul_le_mul_of_nonneg_left h₂ (bin_nonneg _ _))

theorem loss_new_lower (hm : 60 ≤ m) (hk : 2 ≤ k) :
    ((m:ℝ)+1)*N (m-1) (k-2)+(m:ℝ)*N m (k-2) - 4*N m (k-2)/k -
      (if k=2 then (m:ℝ)+1 else 0) ≤ lossNew m (m+1) k := by
  have hm' : (1:ℝ) ≤ m := by exact_mod_cast (show 1 ≤ m by omega)
  have hk' : (2:ℝ) ≤ k := by exact_mod_cast hk
  obtain ⟨⟨h₁,_⟩,⟨h₂,_⟩⟩ := odd_rms hm' hk'
  unfold lossNew
  by_cases he : k = 2
  · subst k
    norm_num [N] at h₁ ⊢
    linarith only [h₁]
  · rw [ite_eq_right he,ite_eq_right he,Nat.cast_add,Nat.cast_one,Nat.add_sub_cancel]
    have h₃ := mul_le_mul_of_nonneg_right (choose_le m (k-2)) (by positivity : 0 ≤ 3/(k:ℝ))
    have h₄ := mul_le_mul_of_nonneg_left h₁ (bin_nonneg (m-1) (k-2))
    have h₅ := mul_le_mul_of_nonneg_left h₂ (bin_nonneg m (k-2))
    simp only [div_eq_mul_inv] at h₃ h₄ h₅ ⊢
    linarith only [h₃,h₄,h₅]

private theorem even_rms {m k : ℝ} (hm : 1 ≤ m) (hk : 2 ≤ k) :
    m-1 ≤ lossRMS m m k := by
  have hp : 0 < k := by linarith
  apply Real.le_sqrt_of_sq_le
  rw [le_div_iff₀ hp]
  linarith only [mul_nonneg (show 0 ≤ k-2 by linarith) (show 0 ≤ 2*m-1 by linarith)]

private theorem even_count (hm : 60 ≤ m) (hk : 2 ≤ k) :
    N (m-1) (k-1) ≤ N (m-1) (k-2) * ((m:ℝ)-1) := by
  have h := bin_next (m-1) (k-2)
  rw [show k-2+1 = k-1 by omega,Nat.cast_sub (show 1 ≤ m by omega),Nat.cast_one] at h
  linarith only [h, mul_nonneg (Nat.cast_nonneg (k-2) (α:=ℝ)) (bin_nonneg (m-1) (k-2)),
    mul_nonneg (Nat.cast_nonneg (k-2) (α:=ℝ)) (bin_nonneg (m-1) (k-1))]

theorem loss_even (hm : 60 ≤ m) (hk : 2 ≤ k) : lossOld m m k ≤ lossNew m m k := by
  have hm' : (1:ℝ) ≤ m := by exact_mod_cast (show 1 ≤ m by omega)
  have hk' : (2:ℝ) ≤ k := by exact_mod_cast hk
  have h₁ := (decrease_bounds hm' le_rfl hk').2.2
  have h₂ := even_rms hm' hk'
  unfold lossOld lossNew
  split
  · next he =>
      subst k
      norm_num [N,Nat.cast_sub (show 1 ≤ m by omega)] at h₁ h₂ ⊢
      linarith only [h₂,mul_le_mul_of_nonneg_left h₁ (show 0 ≤ (m:ℝ)-1 by linarith)]
  · have h₃ : N (m-1) (k-1) * lossDecrease m k ≤ N (m-1) (k-2) * lossRMS m m k := by
      calc
        _ ≤ N (m-1) (k-1) * 1 := mul_le_mul_of_nonneg_left
          (h₁.trans ((div_le_iff₀ (by linarith : 0 < (k:ℝ))).mpr (by linarith))) (bin_nonneg _ _)
        _ ≤ N (m-1) (k-2) * ((m:ℝ)-1) := by rw [mul_one]; exact even_count hm hk
        _ ≤ _ := mul_le_mul_of_nonneg_left h₂ (bin_nonneg _ _)
    exact add_le_add h₃ h₃
end Six
