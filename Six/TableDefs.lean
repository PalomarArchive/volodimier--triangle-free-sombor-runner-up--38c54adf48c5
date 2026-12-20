module
public import Six.CertDefs
public import Six.Criteria
@[expose] public section
noncomputable section
namespace Six
open CS

def Bracket (n k : ℕ) (g : Bool → ℕ) (v : ℝ) : Prop :=
  (g false:ℝ) ≤ (digits:ℝ)*N n k * (n*v) ∧ (digits:ℝ)*N n k*(n*v) ≤ (g true:ℝ)

/-- Scale on normalized n-times scores. -/
def tableScale (n k : ℕ) : ℕ := digits * quickC n k

/-- Upper bound on the loss from moving, at the same scale. -/
def tableGap (n k : ℕ) : ℕ := topN n k true - moveN n k false

def farOK (n k : ℕ) : Bool :=
  let q := if n%2 = 0 then 4 else 6
  if k = 2 then 2*(n-1)*tableGap n k < tableScale n k*n*q
  else 4*tableGap n k < tableScale n k*(4*q-1)

def cycleOK (n k : ℕ) : Bool :=
  let p := n/2-1
  if 6 ≤ n ∧ (n ≠ 7 ∨ 5 ≤ k) then
    if k = 2 then 2*(n-1)*tableGap n k < tableScale n k*n*p
    else 4*n*tableGap n k < tableScale n k*(4*n*p+4*((n/2)*(n/2+n%2)-p)-n)
  else true

def prizeOK (n k : ℕ) : Bool :=
  if n%2 = 0 ∨ k ≤ (if n < 11 then 4 else if n < 21 then 5 else if n < 53 then 6 else 7)
  then (n = 5 && k = 4) || eraseN n k true < moveN n k false
  else moveN n k true < eraseN n k false

def sevenOK (n k : ℕ) : Bool :=
  if n = 7 ∧ k ≤ 4 then tableScale n k*n*(if k = 2 then 72 else if k = 3 then 100 else 113)
    < 40*moveN n k false
  else true

def fiveOK (n k : ℕ) : Bool :=
  if n = 5 then
    if k ≤ 3 then tableScale n k*n < moveN n k false
    else if k = 4 then moveN n k true < 2*tableScale n k*n && eraseN n k true < 2*tableScale n k*n
    else 2*tableScale n k*n < eraseN n k false
  else true

def entryOK (n k : ℕ) : Bool :=
  farOK n k && cycleOK n k && prizeOK n k && sevenOK n k && fiveOK n k

def rowOK (n : ℕ) : ℕ → Bool
  | 0 => true
  | k+1 => if k ≥ 1 then entryOK n (k+1) && rowOK n k else true

def blockOK (lo : ℕ) : ℕ → Bool
  | 0 => true
  | t+1 => rowOK (lo+t) (lo+t) && blockOK lo t

end Six
