module
public import Six.MomScale

/-!
Comparison of the averages over all k-sets. The same tangent point works
for the two graphs, so the first moments cancel to within 2/n for odd n.
-/

@[expose] public section
noncomputable section
namespace Six
open Finset CS SimpleGraph

variable {n k : ℕ}

private lemma translate_parts (hn : 4 ≤ n) {c d : Fin n → Fin 2}
    (hc : part c 0 = n/2) (hd : part d 0 = n/2-1) :
    (n%2 = 0 → (part c 0 : ℝ) = (n:ℝ)/2-0 ∧ (part d 0 : ℝ) = (n:ℝ)/2-1) ∧
    (n%2 = 1 → (part c 0 : ℝ) = (n:ℝ)/2-0.5 ∧ (part d 0 : ℝ) = (n:ℝ)/2-1.5) := by
  have h : (part c 0 : ℝ) = part d 0 + 1 := by
    exact_mod_cast (show part c 0 = part d 0 + 1 by omega)
  constructor
  · intro he
    have e : (n:ℝ) = 2 * part c 0 := by exact_mod_cast (show n = 2 * part c 0 by omega)
    constructor <;> linarith
  · intro ho
    have e : (n:ℝ) = 2 * part c 0 + 1 := by exact_mod_cast (show n = 2 * part c 0 + 1 by omega)
    constructor <;> linarith

private lemma move_bound (hn : 4 ≤ n) (hk : 2 ≤ k) (hkn : k ≤ n)
    {c d : Fin n → Fin 2} {w z : ℝ} (hw : 0 ≤ w) (hz : 0 ≤ z)
    (hc : (part c 0 : ℝ) = (n:ℝ)/2-w) (hd : (part d 0 : ℝ) = (n:ℝ)/2-z) :
    (n:ℝ)*(u (multi c) k - u (multi d) k) ≤ 2*z^2-w^2 := by
  have hn' : 4 ≤ (n:ℝ) := by exact_mod_cast hn
  have hnz : 2*z ≤ n := by linarith only [hd, (Nat.cast_nonneg (part d 0) : (0:ℝ) ≤ part d 0)]
  have et := mom_identity (multi c) hk hkn
  have ea := mom_identity (multi d) hk hkn
  rw [(mom_multi hw hc).1] at et
  rw [(mom_multi hz hd).1] at ea
  have err := momErr_uniform (multi d) hz hnz (mom_multi hz hd).2.2 hk hkn
  apply le_of_mul_le_mul_left _ (by linarith : 0 < (n:ℝ))
  linarith only [et, ea, mul_le_mul_of_nonneg_left err (Nat.cast_nonneg n),
    mul_nonneg (Nat.cast_nonneg n) (momErr_nonneg (multi c) k)]

theorem u_move (hn : 4 ≤ n) (hk : 2 ≤ k) (hkn : k ≤ n) {c d : Fin n → Fin 2}
    (hc : part c 0 = n/2) (hd : part d 0 = n/2-1) :
    (n:ℝ)*(u (multi c) k - u (multi d) k) ≤ if n % 2 = 0 then 2 else 4.25 := by
  obtain ⟨he,ho⟩ := translate_parts hn hc hd
  split
  · next h =>
      obtain ⟨h1,h2⟩ := he h
      linarith only [move_bound hn hk hkn (by norm_num) (by norm_num) h1 h2]
  · next h =>
      obtain ⟨h1,h2⟩ := ho (by omega)
      linarith only [move_bound hn hk hkn (by norm_num) (by norm_num) h1 h2]

theorem u_even (hn : 120 ≤ n) (hk : 2 ≤ k) (hkn : k ≤ n)
    {c d : Fin n → Fin 2} (hc : part c 0 = n/2) (hd : part d 0 = n/2-1)
    (x y : Fin n) (hx : c x = 0) (hy : c y = 1) (he : n % 2 = 0) :
    0.983 - 1.02 / (k:ℝ) ≤ (n:ℝ)*(u (multi d) k - u (cut c x y) k) := by
  have hn' : 120 ≤ (n:ℝ) := by exact_mod_cast hn
  have hk' : 2 ≤ (k:ℝ) := by exact_mod_cast hk
  obtain ⟨hc',hd'⟩ := (translate_parts (by omega) hc hd).1 he
  have et := mom_identity (cut c x y) hk hkn
  have ea := mom_identity (multi d) hk hkn
  rw [(mom_cut (by omega) hc x y hx hy hc').1] at et
  rw [(mom_multi (by norm_num) hd').1] at ea
  have err : momErr (multi d) k ≤ 1.02 / k := by
    apply (le_div_iff₀' (by linarith : 0 < (k:ℝ))).mpr
    exact mom_even_moved hn hk hkn hd'
  apply le_of_mul_le_mul_left _ (by linarith : 0 < (n:ℝ))
  linarith only [hn', et, ea, mul_le_mul_of_nonneg_left err (Nat.cast_nonneg n),
    mul_nonneg (Nat.cast_nonneg n) (momErr_nonneg (cut c x y) k)]

set_option maxHeartbeats 600000 in
theorem u_odd (hn : 120 ≤ n) (hk : 2 ≤ k) (hkn : k ≤ n)
    {c d : Fin n → Fin 2} (hc : part c 0 = n/2) (hd : part d 0 = n/2-1)
    (x y : Fin n) (hx : c x = 0) (hy : c y = 1) (ho : n % 2 = 1) :
    1.91 < (n:ℝ)*k*(u (cut c x y) k - u (multi d) k) ∧
    (n:ℝ)*k*(u (cut c x y) k - u (multi d) k) < 2.34 := by
  have hn' : 120 ≤ (n:ℝ) := by exact_mod_cast hn
  have hk' : 2 ≤ (k:ℝ) := by exact_mod_cast hk
  have hkn' : (k:ℝ) ≤ n := by exact_mod_cast hkn
  obtain ⟨hc',hd'⟩ := (translate_parts (by omega) hc hd).2 ho
  have et := mom_identity (cut c x y) hk hkn
  have ea := mom_identity (multi d) hk hkn
  rw [(mom_cut (by omega) hc x y hx hy hc').1] at et
  rw [(mom_multi (by norm_num) hd').1] at ea
  have idn :
      (n:ℝ)*((n:ℝ)-1) * (n*k*(u (cut c x y) k - u (multi d) k)) =
        2*k*((n:ℝ)-1) + (n:ℝ)*(((n:ℝ)-1)*k*momErr (multi d) k) -
        (n:ℝ)*(((n:ℝ)-1)*k*momErr (cut c x y) k) := by
    linear_combination ((n:ℝ)-1)*(k:ℝ)*et - ((n:ℝ)-1)*(k:ℝ)*ea
  obtain ⟨alo,ahi⟩ := mom_odd_moved hn hk hkn hd'
  have ehi := mom_odd_deleted hn hk hkn hc x y hx hy hc'
  have np : 0 < (n:ℝ) := by linarith
  have np' : 0 < (n:ℝ)-1 := by linarith
  have kp' : 0 < (k:ℝ)-1 := by linarith
  have sp := mul_pos np np'
  have s1 := mul_pos np kp'
  constructor
  · apply lt_of_mul_lt_mul_left _ sp.le
    rw [idn]
    have s2 := mul_nonneg (sub_nonneg.mpr hkn') (by linarith : 0 ≤ 2 + 0.006*(n:ℝ))
    linarith only [s1, s2, mul_le_mul_of_nonneg_left alo np.le, mul_le_mul_of_nonneg_left ehi np.le]
  · apply lt_of_mul_lt_mul_left _ sp.le
    rw [idn]
    have s2 := mul_nonneg (sub_nonneg.mpr hkn') (by linarith : 0 ≤ 0.03*(n:ℝ)-2)
    have elo := mul_nonneg (mul_nonneg sp.le (Nat.cast_nonneg k)) (momErr_nonneg (cut c x y) k)
    linarith only [s1, s2, mul_le_mul_of_nonneg_left ahi np.le, elo]

end Six
