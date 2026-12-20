module
public import Six.MomValues

/-!
Scalar inequalities for the square-root error. In each estimate the factors
n−k and k−1 are nonnegative and add up to n−1. Bounds on the two coefficients
therefore apply simultaneously to all k, even close to n.
-/

@[expose] public section
noncomputable section
namespace Six
open Finset CS SimpleGraph

variable {n k : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]

theorem mom_scaled_upper {w C D : ℝ} (hw : 0 ≤ w) (hw' : 2*w ≤ n)
    (hd : ∀ v, (n:ℝ)/2-w ≤ G.degree v ∧ (G.degree v:ℝ) ≤ (n:ℝ)/2+w)
    (hk : 2 ≤ k) (hkn : k ≤ n)
    (hc : momTwo G ≤ C * n * ((n:ℝ)-w)^2) (hd' : (momOne G)^2 ≤ D * n * ((n:ℝ)-w)^2) :
    (n-1:ℝ) * k * momErr G k ≤ ((n:ℝ)-k)*C + (k-1:ℝ)*D := by
  have hn : 2 ≤ (n:ℝ) := by exact_mod_cast (show 2 ≤ n by omega)
  have hk' : 2 ≤ (k:ℝ) := by exact_mod_cast hk
  have hkn' : (k:ℝ) ≤ n := by exact_mod_cast hkn
  have hpos : 0 < (n:ℝ) * ((n:ℝ)-w)^2 := by
    have : 0 < (n:ℝ)-w := by linarith
    positivity
  apply le_of_mul_le_mul_left _ hpos
  have h := (momErr_bounds G hw hw' hd hk hkn).1
  linarith only [h, mul_le_mul_of_nonneg_left hc (sub_nonneg.mpr hkn'),
    mul_le_mul_of_nonneg_left hd' (by linarith only [hk'] : 0 ≤ (k:ℝ)-1)]

theorem mom_scaled_lower {w C : ℝ} (hw : 0 ≤ w) (hw' : 2*w ≤ n)
    (hd : ∀ v, (n:ℝ)/2-w ≤ G.degree v ∧ (G.degree v:ℝ) ≤ (n:ℝ)/2+w)
    (hk : 2 ≤ k) (hkn : k ≤ n)
    (hc : C * n * ((n:ℝ)+w)^2 ≤ momTwo G) :
    ((n:ℝ)-k)*C ≤ (n-1:ℝ) * k * momErr G k := by
  have hn : 2 ≤ (n:ℝ) := by exact_mod_cast (show 2 ≤ n by omega)
  have hk' : 2 ≤ (k:ℝ) := by exact_mod_cast hk
  have hkn' : (k:ℝ) ≤ n := by exact_mod_cast hkn
  have hpos : 0 < (n:ℝ) * ((n:ℝ)+w)^2 := by positivity
  apply le_of_mul_le_mul_left _ hpos
  have h := (momErr_bounds G hw hw' hd hk hkn).2
  linarith only [h, mul_le_mul_of_nonneg_left hc (sub_nonneg.mpr hkn'),
    mul_nonneg (by linarith only [hk'] : 0 ≤ (k:ℝ)-1) (sq_nonneg (momOne G))]

private theorem polynomials_odd {z : ℝ} (hz : 120 ≤ z) :
    let A := z * (1.5:ℝ)^2 * (z^2-3*1.5^2)
    let E := z * (0.5:ℝ)^2 * (z^2-3*0.5^2) + 2*(z-1)^2 - 12*(z-1)*0.5^2
    2.19 * z * (z+1.5)^2 ≤ A ∧ A ≤ 2.31 * z * (z-1.5)^2 ∧
    (-z*1.5^2)^2 ≤ 0.044 * z * (z-1.5)^2 ∧
    E ≤ 0.274 * z * (z-(0.5+1))^2 ∧
    (-z*0.5^2-2*z+2)^2 ≤ 0.044 * z * (z-(0.5+1))^2 := by
  dsimp only
  have h := sub_nonneg.mpr hz
  have h2 := pow_nonneg h 2
  have h3 := pow_nonneg h 3
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> linarith only [h, h2, h3]

private theorem polynomials_even {z : ℝ} (hz : 120 ≤ z) :
    z * (1:ℝ)^2 * (z^2-3*1^2) ≤ 1.02 * z * (z-1)^2 ∧
    (-z*1^2)^2 ≤ 1.02 * z * (z-1)^2 := by
  have h := sub_nonneg.mpr hz
  have h2 := pow_nonneg h 2
  have h3 := pow_nonneg h 3
  constructor <;> linarith only [h, h2, h3]

theorem mom_odd_moved (hn : 120 ≤ n) (hk : 2 ≤ k) (hkn : k ≤ n)
    {d : Fin n → Fin 2} (hd : (part d 0 : ℝ) = (n:ℝ)/2-1.5) :
    ((n:ℝ)-k)*2.19 ≤ (n-1:ℝ)*k*momErr (multi d) k ∧
    (n-1:ℝ)*k*momErr (multi d) k ≤ ((n:ℝ)-k)*2.31 + (k-1:ℝ)*0.044 := by
  have hn' : 120 ≤ (n:ℝ) := by exact_mod_cast hn
  obtain ⟨h1,h2,hdg⟩ := mom_multi (by norm_num : (0:ℝ) ≤ 1.5) hd
  obtain ⟨a,b,c,_,_⟩ := polynomials_odd hn'
  refine ⟨mom_scaled_lower _ (by norm_num : (0:ℝ) ≤ 1.5) (by linarith) hdg hk hkn ?_,
    mom_scaled_upper _ (by norm_num : (0:ℝ) ≤ 1.5) (by linarith) hdg hk hkn ?_ ?_⟩
  · rw [h2]; exact a
  · rw [h2]; exact b
  · rw [h1]; exact c

theorem mom_odd_deleted (hn : 120 ≤ n) (hk : 2 ≤ k) (hkn : k ≤ n)
    {c : Fin n → Fin 2} (hc : part c 0 = n/2) (x y : Fin n) (hx : c x = 0) (hy : c y = 1)
    (hw : (part c 0 : ℝ) = (n:ℝ)/2-0.5) :
    (n-1:ℝ)*k*momErr (cut c x y) k ≤ ((n:ℝ)-k)*0.274 + (k-1:ℝ)*0.044 := by
  have hn' : 120 ≤ (n:ℝ) := by exact_mod_cast hn
  obtain ⟨h1,h2,hdg⟩ := mom_cut (by omega) hc x y hx hy hw
  obtain ⟨_,_,_,a,b⟩ := polynomials_odd hn'
  refine mom_scaled_upper _ (by norm_num : (0:ℝ) ≤ 0.5+1) (by linarith) hdg hk hkn ?_ ?_
  · rw [h2]; exact a
  · rw [h1]; exact b

theorem mom_even_moved (hn : 120 ≤ n) (hk : 2 ≤ k) (hkn : k ≤ n)
    {d : Fin n → Fin 2} (hd : (part d 0 : ℝ) = (n:ℝ)/2-1) :
    (k:ℝ)*momErr (multi d) k ≤ 1.02 := by
  have hn' : 120 ≤ (n:ℝ) := by exact_mod_cast hn
  obtain ⟨h1,h2,hdg⟩ := mom_multi (by norm_num : (0:ℝ) ≤ 1) hd
  obtain ⟨a,b⟩ := polynomials_even hn'
  rw [← h2] at a
  rw [← h1] at b
  have h := mom_scaled_upper _ (by norm_num : (0:ℝ) ≤ 1) (by linarith) hdg hk hkn a b
  apply le_of_mul_le_mul_left _ (by linarith : 0 < (n:ℝ)-1)
  linarith only [h]

end Six
