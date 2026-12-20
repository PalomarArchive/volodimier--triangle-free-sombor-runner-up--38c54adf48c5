module
public import Six.Envelope
public import Six.LossFastDefs
@[expose] public section
noncomputable section
namespace Six

def direct (n k : ℕ) : Bool :=
  n ≤ 7 || (k = 5 && (n = 9 || n = 11)) ||
  (k = 6 && 17 ≤ n && n ≤ 21) || (k = 7 && 41 ≤ n && n ≤ 61)

/-- Integer bounds on n times the sum over all k-sets, at scale digits.
The two inputs a and b are the part sizes before an optional deletion. -/
def sumN (a b k : ℕ) (del upper : Bool) : ℕ :=
  if direct (a+b) k then
    (a+b) * (if del then cutN a b k upper else fullN a b k upper)
  else approxN (a+b) k (b-a) del upper

/-- Outward bounds for the connected sum, scaled by n * digits. -/
def valueN (a b k : ℕ) (del upper : Bool) : ℕ :=
  sumN a b k del upper - (a+b) * lossN a b k del (!upper)

def topN (n k : ℕ) (upper : Bool) : ℕ := valueN (n/2) (n-n/2) k false upper
def moveN (n k : ℕ) (upper : Bool) : ℕ := valueN (n/2-1) (n-(n/2-1)) k false upper
def eraseN (n k : ℕ) (upper : Bool) : ℕ := valueN (n/2) (n-n/2) k true upper

end Six
