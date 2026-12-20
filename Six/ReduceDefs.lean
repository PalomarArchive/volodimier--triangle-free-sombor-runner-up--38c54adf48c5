module
public import Six.Basic
@[expose] public section
noncomputable section
namespace Six
open Finset SimpleGraph CS

def h0 (n : ℕ) : ℝ := ((n/2:ℕ):ℝ)-1
def h1 (n : ℕ) : ℝ := if n%2=0 then 4 else 6
def b0 (n k : ℕ) : ℝ :=
  if k=2 then (n:ℝ)*h0 n/(2*((n:ℝ)-1))
  else h0 n + (edges (turanGraph n 2) - h0 n)/(n:ℝ) - 1/4
def b1 (n k : ℕ) : ℝ :=
  if k=2 then (n:ℝ)*h1 n/(2*((n:ℝ)-1)) else h1 n - 1/4

theorem red_turan_product (n : ℕ) :
    edges (turanGraph n 2) = ((n/2:ℕ):ℝ) * (((n/2:ℕ):ℝ) + (n%2:ℕ)) := by
  let c := colors n 2 (by decide)
  have he : edges (turanGraph n 2) = edges (multi c) := by
    congr 1
    exact (turan_colors _ _ _).symm
  have ht := parts_two c
  rw [Fintype.card_fin] at ht
  have hb : Balanced (part c) := colors_balanced _ _ _
  have := hb 0 1
  have := hb 1 0
  rw [he, edges_multi_two]
  rcases le_total (part c 0) (part c 1) with h|h
  · rw [show part c 0 = n/2 by omega, show part c 1 = n/2 + n%2 by omega, Nat.cast_add]
  · rw [show part c 1 = n/2 by omega, show part c 0 = n/2 + n%2 by omega, Nat.cast_add, mul_comm]

end Six
