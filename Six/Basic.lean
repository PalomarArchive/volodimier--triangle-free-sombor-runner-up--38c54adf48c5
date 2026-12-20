module
public import Connected.Gap
public import Connected.Iso
@[expose] public section
noncomputable section
namespace Six
open Finset SimpleGraph CS
variable {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
def u (k : ℕ) : ℝ := (∑ s ∈ (univ : Finset (Fin n)).powersetCard k, weight G s / Real.sqrt k) / N n k
def f (k : ℕ) : ℝ := score G k / Real.sqrt k / N n k
def loss (k : ℕ) : ℝ := u G k - f G k
def moveWins (n k : ℕ) : Prop := n % 2 = 0 ∨ k ≤ (if n < 11 then 4 else if n < 21 then 5 else if n < 53 then 6 else 7)
def Bicol (G : SimpleGraph (Fin n)) : Prop := ∃ c : Fin n → Fin 2, G ≤ multi c
def cut (c : Fin n → Fin 2) (x y : Fin n) : SimpleGraph (Fin n) :=
  multi c \ edge x y
instance cutDec (c : Fin n → Fin 2) (x y : Fin n) : DecidableRel (cut c x y).Adj := by
  unfold cut
  infer_instance
end Six
