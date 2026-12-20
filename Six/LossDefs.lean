module
public import Six.Basic
@[expose] public section
noncomputable section
namespace Six
open Finset SimpleGraph CS

/-- Decrease for a group previously inside a part, containing one endpoint
whose original degree is d. -/
def lossDecrease (d k : ℝ) : ℝ := d - Real.sqrt (d^2 - (2*d-1)/k)

/-- RMS of a group containing both endpoints and k−2 additional vertices of degree d. -/
def lossRMS (d e k : ℝ) : ℝ := Real.sqrt (((d-1)^2 + (e-1)^2 + (k-2)*d^2) / k)

def lossOld (a b k : ℕ) : ℝ :=
  N (a-1) (k-1) * lossDecrease b k + N (b-1) (k-1) * lossDecrease a k

def lossNew (a b k : ℕ) : ℝ :=
  if k = 2 then lossRMS b a 2 else
    N (a-1) (k-2) * lossRMS b a k + N (b-1) (k-2) * lossRMS a b k

end Six
