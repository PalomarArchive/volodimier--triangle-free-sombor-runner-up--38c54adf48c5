module
public import Six.Envelope
public import Six.FiniteFormsFast

/-!
Connect the executable bounds to the exact moments of both candidate graphs.
The integer r is the difference of the two part sizes before any deletion.
-/

@[expose] public section
noncomputable section
namespace Six
open Finset CS SimpleGraph

variable {n k : ℕ}

private lemma radius_real {a : ℕ} (h : 2*a ≤ n) :
    (a:ℝ) = (n:ℝ)/2 - ((n-a-a:ℕ):ℝ)/2 := by
  rw [Nat.cast_sub (show a ≤ n-a by omega), Nat.cast_sub (show a ≤ n by omega)]
  ring

private lemma n_sq_r {r : ℕ} (hr : r ≤ n) :
    3*r^2 ≤ 4*n^2 ∧ n*r^2 ≤ n^3 := by
  have hh : r^2 ≤ n^2 := Nat.pow_le_pow_left hr _
  constructor
  · omega
  · rw [pow_succ n 2, Nat.mul_comm (n^2)]
    exact Nat.mul_le_mul_left n hh

private lemma total_cast (n k : ℕ) :
    (↑(digits * quickC n k : ℕ):ℝ) = (digits:ℝ)*N n k := by
  rw [Nat.cast_mul, quickC_eq]; rfl

theorem approx_multi (hn : 4 ≤ n) (hk : 2 ≤ k) (hkn : k ≤ n)
    {c : Fin n → Fin 2} (hc : part c 0 = n/2 ∨ part c 0 = n/2-1) :
    let r := n-part c 0-part c 0
    (approxN n k r false false:ℝ) ≤ (digits:ℝ)*N n k*(n*u (multi c) k) ∧
    (digits:ℝ)*N n k*(n*u (multi c) k) ≤ approxN n k r false true := by
  let r := n-part c 0-part c 0
  have hr : r ≤ n := by unfold r; omega
  obtain ⟨hl,hu⟩ := n_sq_r hr
  have he : (part c 0 : ℝ) = (n:ℝ)/2 - (r:ℝ)/2 := radius_real (by omega)
  obtain ⟨h1,h2,h3⟩ := mom_multi (by positivity) he
  have hp : numOne n r false ≤ 2*n^3 := by simp [numOne]; omega
  have ha : (numOne n r false:ℝ) = -4*momOne (multi c) := by
    rw [h1]; simp [numOne]; ring
  have hb : (numTwo n r false:ℝ) = 16*momTwo (multi c) := by
    rw [h2]
    simp only [numTwo, Bool.false_eq_true, ↓reduceIte, Nat.add_zero, Nat.cast_mul, Nat.cast_sub hl]
    push_cast
    ring
  have hh := envelope (multi c) hn hk hkn (numOne n r false) (numTwo n r false) r hr hp ha hb h3
  rw [total_cast] at hh
  exact hh

theorem approx_cut (hn : 4 ≤ n) (hk : 2 ≤ k) (hkn : k ≤ n)
    {c : Fin n → Fin 2} (hc : part c 0 = n/2) {x y : Fin n} (hx : c x = 0) (hy : c y = 1) :
    let r := n-part c 0-part c 0
    (approxN n k r true false:ℝ) ≤ (digits:ℝ)*N n k*(n*u (cut c x y) k) ∧
    (digits:ℝ)*N n k*(n*u (cut c x y) k) ≤ approxN n k r true true := by
  let r := n-part c 0-part c 0
  have hr : r ≤ 1 := by unfold r; omega
  obtain ⟨hl,hu⟩ := n_sq_r (show r ≤ n by omega)
  have he : (part c 0 : ℝ) = (n:ℝ)/2 - (r:ℝ)/2 := radius_real (by omega)
  obtain ⟨h1,h2,h3⟩ := mom_cut hn hc x y hx hy he
  have hp : numOne n r true ≤ 2*n^3 := by
    have hs : 8*(n-1) ≤ n^3 := by
      calc
        _ ≤ 8*n := Nat.mul_le_mul_left 8 (by omega)
        _ ≤ n^2*n := Nat.mul_le_mul_right _ (by nlinarith)
        _ = n^3 := by ring
    simp only [numOne, ↓reduceIte]; omega
  have ha : (numOne n r true:ℝ) = -4*momOne (cut c x y) := by
    rw [h1]
    simp only [numOne, ↓reduceIte, Nat.cast_add, Nat.cast_mul, Nat.cast_sub (show 1 ≤ n by omega)]
    push_cast
    ring
  have hb : (numTwo n r true:ℝ) = 16*momTwo (cut c x y) := by
    have hh : 48*(n-1)*r^2 ≤ 32*(n-1)^2 := by
      have hh' : 3 ≤ n-1 := by omega
      have hr' : r^2 ≤ 1 := by interval_cases r <;> decide
      calc
        _ ≤ 48*(n-1)*1 := Nat.mul_le_mul_left _ hr'
        _ ≤ 32*(n-1)^2 := by nlinarith
    rw [h2]
    simp only [numTwo, ↓reduceIte, Nat.cast_add, Nat.cast_mul, Nat.cast_sub hl,
      Nat.cast_sub hh, Nat.cast_pow, Nat.cast_sub (show 1 ≤ n by omega)]
    push_cast
    ring
  have hd : (↑(r+2:ℕ):ℝ)/2 = (r:ℝ)/2+1 := by push_cast; ring
  rw [← hd] at h3
  have hh := envelope (cut c x y) hn hk hkn (numOne n r true) (numTwo n r true) (r+2)
    (by omega) hp ha hb h3
  rw [total_cast] at hh
  exact hh

end Six
