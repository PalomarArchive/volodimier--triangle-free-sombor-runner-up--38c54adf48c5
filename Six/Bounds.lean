module
public import Six.Approx
public import Six.FiniteForms
public import Six.LossFast
public import Six.TableDefs

/-! Interpretation of the finite certificate. Missing-set bounds are always
subtracted in reverse order. Truncation at zero is safe by nonnegativity. -/
@[expose] public section
noncomputable section
namespace Six
open Finset CS SimpleGraph
variable {n k : ℕ}

private theorem sub_bracket (a b : Bool → ℕ) {x y : ℝ} (h : 0 ≤ x-y)
    (hx : (a false:ℝ) ≤ x ∧ x ≤ a true)
    (hy : (b false:ℝ) ≤ y ∧ y ≤ b true) :
    (↑(a false - b true:ℕ):ℝ) ≤ x-y ∧ x-y ≤ (↑(a true - b false:ℕ):ℝ) := by
  constructor
  · rcases le_total (b true) (a false) with r|r
    · rw [Nat.cast_sub r]
      exact sub_le_sub hx.1 hy.2
    rw [Nat.sub_eq_zero_of_le r,Nat.cast_zero]
    exact h
  · have h' : b false ≤ a true :=
      (Nat.cast_le (α:=ℝ)).mp (hy.1.trans ((sub_nonneg.mp h).trans hx.2))
    rw [Nat.cast_sub h']
    exact sub_le_sub hx.2 hy.1

private theorem bracket_sub (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (a b : ℕ) (hab : a+b = n) (del : Bool)
    (hu : Bracket n k (sumN a b k del) (u G k))
    (hl : (lossN a b k del false : ℝ) ≤ digits * (N n k * loss G k) ∧
      (digits:ℝ) * (N n k * loss G k) ≤ lossN a b k del true) :
    Bracket n k (valueN a b k del) (f G k) := by
  let scale := (digits:ℝ)*N n k
  have he : scale * (n * u G k) - scale * (n * loss G k) = scale * (n * f G k) := by
    unfold loss
    ring
  have hn : 0 ≤ scale * (n * u G k) - scale * (n * loss G k) := by
    rw [he]
    unfold scale f score weight N
    positivity
  have hll : Bracket n k (fun j => (a+b)*lossN a b k del j) (loss G k) := by
    unfold Bracket
    rw [hab,Nat.cast_mul, Nat.cast_mul,show (digits:ℝ)*N n k*(n*loss G k) =
        n*((digits:ℝ)*(N n k*loss G k)) by ring]
    exact ⟨mul_le_mul_of_nonneg_left hl.1 (Nat.cast_nonneg n),
      mul_le_mul_of_nonneg_left hl.2 (Nat.cast_nonneg n)⟩
  have h := sub_bracket (sumN a b k del) (fun j => (a+b)*lossN a b k del j) hn hu hll
  rw [he] at h
  exact h

private theorem bracket_direct (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (g : Bool → ℕ) (v : ℝ) (hv : N n k * u G k = v)
    (hg : (g false:ℝ) ≤ digits*v ∧ (digits:ℝ)*v ≤ g true) :
    Bracket n k (fun j => n*g j) (u G k) := by
  unfold Bracket
  rw [Nat.cast_mul, Nat.cast_mul,show (digits:ℝ)*N n k*(n*u G k) =
    n*((digits:ℝ)*(N n k*u G k)) by ring,hv]
  exact ⟨mul_le_mul_of_nonneg_left hg.1 (Nat.cast_nonneg n),
         mul_le_mul_of_nonneg_left hg.2 (Nat.cast_nonneg n)⟩

theorem bracket_full (hn : 4 ≤ n) (hk : 2 ≤ k) (hkn : k ≤ n)
    {c : Fin n → Fin 2} (hc : part c 0 = n/2 ∨ part c 0 = n/2-1) :
    Bracket n k (valueN (part c 0) (n-part c 0) k false) (f (multi c) k) := by
  have h : part c 0 + (n-part c 0) = n := by omega
  apply bracket_sub _ _ _ h _ _ (lossN_full c hk hkn)
  unfold Bracket
  simp only [sumN, h, Bool.false_eq_true, ↓reduceIte]
  split
  · exact bracket_direct _ _ _ (u_multi c hk hkn) (fullN_bounds _ _ _ (by omega))
  · exact approx_multi hn hk hkn hc

theorem bracket_cut (hn : 4 ≤ n) (hk : 2 ≤ k) (hkn : k ≤ n)
    {c : Fin n → Fin 2} (hc : part c 0 = n/2)
    {x y : Fin n} (hx : c x = 0) (hy : c y = 1) :
    Bracket n k (eraseN n k) (f (cut c x y) k) := by
  unfold eraseN
  rw [← hc]
  have h : part c 0 + (n-part c 0) = n := by omega
  apply bracket_sub _ _ _ h _ _ (lossN_cut hx hy hk hkn)
  unfold Bracket
  simp only [sumN, h, ↓reduceIte]
  split
  · exact bracket_direct _ _ _ (u_cut hx hy hk hkn) (cutN_bounds _ _ _ (by omega))
  · exact approx_cut hn hk hkn hc hx hy

end Six
