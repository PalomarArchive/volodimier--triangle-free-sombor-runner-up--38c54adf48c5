module
public import Six.MomSample

/-!
Square-root error around the common point n/2. Squaring once more eliminates
the radicals from both error bounds. The two sample moments from MomSample
then give bounds for every k at once.
-/
@[expose] public section
noncomputable section
namespace Six
open Finset CS SimpleGraph

variable {n k : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]

def momShift (v : Fin n) : ℝ := ((G.degree v):ℝ)^2 - (n:ℝ)^2/4
def momOne : ℝ := ∑ v, momShift G v
def momTwo : ℝ := ∑ v, (momShift G v)^2
def momErr (k : ℕ) : ℝ :=
  (∑ s ∈ (univ : Finset (Fin n)).powersetCard k, (weight G s / Real.sqrt k - (n:ℝ)/2)^2) / N n k

theorem momErr_nonneg (k : ℕ) : 0 ≤ momErr G k :=
  div_nonneg (sum_nonneg fun _ _ => sq_nonneg _) (Nat.cast_nonneg _)

private lemma deviation (hk : 2 ≤ k) (s : Finset (Fin n)) (hs : s ∈ univ.powersetCard k) :
    (∑ v ∈ s, momShift G v) / k = (weight G s / Real.sqrt k)^2 - (n:ℝ)^2/4 := by
  have kp : 0 < (k:ℝ) := by exact_mod_cast (show 0 < k by omega)
  simp only [momShift, sum_sub_distrib, sum_const, (mem_powersetCard.mp hs).2,
    nsmul_eq_mul, weight, div_pow]
  rw [Real.sq_sqrt (sum_nonneg fun _ _ => sq_nonneg _), Real.sq_sqrt kp.le]
  field_simp

theorem mom_identity (hk : 2 ≤ k) (hkn : k ≤ n) :
    (n:ℝ) * ((n:ℝ) * u G k - (n:ℝ)^2/2 + momErr G k) = momOne G := by
  have hN : 0 < N n k := by unfold N; exact_mod_cast Nat.choose_pos hkn
  have idn (s : Finset (Fin n)) (hs : s ∈ univ.powersetCard k) :
      (∑ v ∈ s, momShift G v) / k =
        n * (weight G s / Real.sqrt k) - (n:ℝ)^2/2 +
        (weight G s / Real.sqrt k - (n:ℝ)/2)^2 := by
    rw [deviation G hk s hs]
    ring
  have e := sample_moment hk hkn (momShift G)
  rw [sum_congr rfl idn, sum_add_distrib, sum_sub_distrib, ← mul_sum, sum_const,
    card_powersetCard, card_univ, Fintype.card_fin, nsmul_eq_mul] at e
  rw [show (↑(n.choose k):ℝ) = N n k by rfl] at e
  unfold u momErr momOne
  apply mul_left_cancel₀ hN.ne'
  rw [mul_left_comm (N n k), mul_add, mul_sub, mul_left_comm (N n k),
    mul_div_cancel₀ _ hN.ne', mul_div_cancel₀ _ hN.ne']
  exact e

private lemma rms_bounds {w : ℝ} (hw : 0 ≤ w) (hw' : 2*w ≤ n)
    (hd : ∀ v, (n:ℝ)/2-w ≤ G.degree v ∧ (G.degree v:ℝ) ≤ (n:ℝ)/2+w)
    (hk : 2 ≤ k) (s : Finset (Fin n)) (hs : s ∈ univ.powersetCard k) :
    (n:ℝ)/2-w ≤ weight G s / Real.sqrt k ∧ weight G s / Real.sqrt k ≤ (n:ℝ)/2+w := by
  have kp : 0 < (k:ℝ) := by exact_mod_cast (show 0 < k by omega)
  have kp' := Real.sqrt_pos.mpr kp
  have hlow : 0 ≤ (n:ℝ)/2-w := by linarith
  constructor
  · apply (le_div_iff₀ kp').mpr
    apply Real.le_sqrt_of_sq_le
    rw [mul_pow, Real.sq_sqrt kp.le, mul_comm, ← (mem_powersetCard.mp hs).2, ← nsmul_eq_mul,
      ← sum_const]
    exact sum_le_sum fun v _ => pow_le_pow_left₀ hlow (hd v).1 _
  · apply (div_le_iff₀ kp').mpr
    apply Real.sqrt_le_iff.mpr
    refine ⟨by positivity, ?_⟩
    rw [mul_pow, Real.sq_sqrt kp.le, mul_comm, ← (mem_powersetCard.mp hs).2, ← nsmul_eq_mul,
      ← sum_const]
    exact sum_le_sum fun v _ => pow_le_pow_left₀ (Nat.cast_nonneg _) (hd v).2 _

theorem momErr_uniform {w : ℝ} (hw : 0 ≤ w) (hw' : 2*w ≤ n)
    (hd : ∀ v, (n:ℝ)/2-w ≤ G.degree v ∧ (G.degree v:ℝ) ≤ (n:ℝ)/2+w)
    (hk : 2 ≤ k) (hkn : k ≤ n) : momErr G k ≤ w^2 := by
  have hN : 0 < N n k := by unfold N; exact_mod_cast Nat.choose_pos hkn
  apply (div_le_iff₀ hN).mpr
  have hc : N n k = ((univ : Finset (Fin n)).powersetCard k).card := by
    rw [card_powersetCard, card_univ, Fintype.card_fin]; rfl
  rw [mul_comm, hc, ← nsmul_eq_mul, ← sum_const]
  refine sum_le_sum fun s hs => ?_
  obtain ⟨hl,hu⟩ := rms_bounds G hw hw' hd hk s hs
  nlinarith only [mul_nonneg (sub_nonneg.mpr hl) (sub_nonneg.mpr hu)]

set_option maxHeartbeats 600000 in
theorem momErr_bounds {w : ℝ} (hw : 0 ≤ w) (hw' : 2*w ≤ n)
    (hd : ∀ v, (n:ℝ)/2-w ≤ G.degree v ∧ (G.degree v:ℝ) ≤ (n:ℝ)/2+w)
    (hk : 2 ≤ k) (hkn : k ≤ n) :
    let K := (n:ℝ) * (n-1:ℝ) * k
    let B := ((n:ℝ)-k)*momTwo G + (k-1:ℝ)*(momOne G)^2
    ((n:ℝ)-w)^2 * (K * momErr G k) ≤ B ∧ B ≤ ((n:ℝ)+w)^2 * (K * momErr G k) := by
  have hN : 0 < N n k := by unfold N; exact_mod_cast Nat.choose_pos hkn
  let K := (n:ℝ) * (n-1:ℝ) * k
  have hn : 2 ≤ (n:ℝ) := by exact_mod_cast (show 2 ≤ n by omega)
  have Kp : 0 ≤ K := by unfold K; exact mul_nonneg (mul_nonneg (by positivity)
    (sub_nonneg.mpr (by linarith))) (by positivity)
  have point (s : Finset (Fin n)) (hs : s ∈ univ.powersetCard k) :
      let E := (weight G s / Real.sqrt k - (n:ℝ)/2)^2
      let F := ((∑ v ∈ s, momShift G v) / k)^2
      ((n:ℝ)-w)^2 * E ≤ F ∧ F ≤ ((n:ℝ)+w)^2 * E := by
    obtain ⟨hl,hu⟩ := rms_bounds G hw hw' hd hk s hs
    dsimp only
    rw [deviation G hk s hs, show (weight G s / Real.sqrt k)^2 - (n:ℝ)^2/4 =
        (weight G s / Real.sqrt k + (n:ℝ)/2) * (weight G s / Real.sqrt k - (n:ℝ)/2) by ring,
        mul_pow]
    constructor
    · exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by linarith) (by linarith) 2)
        (sq_nonneg _)
    · exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by linarith) (by linarith) 2)
        (sq_nonneg _)
  have lo := mul_le_mul_of_nonneg_left (sum_le_sum fun s hs => (point s hs).1) Kp
  have hi := mul_le_mul_of_nonneg_left (sum_le_sum fun s hs => (point s hs).2) Kp
  unfold K at lo hi
  rw [← mul_sum, sample_second hk hkn] at lo
  rw [← mul_sum, sample_second hk hkn] at hi
  dsimp only [momErr, momOne, momTwo]
  constructor
  · rw [← mul_div_assoc, ← mul_div_assoc, div_le_iff₀ hN]
    linarith only [lo]
  · rw [← mul_div_assoc, ← mul_div_assoc, le_div_iff₀ hN]
    linarith only [hi]

end Six
