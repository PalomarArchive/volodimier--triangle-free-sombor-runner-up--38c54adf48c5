module
public import Six.FiniteFormsDefs
@[expose] public section
noncomputable section
namespace Six

/-- Fixed scale used only for the finite check. -/
def digits : ℕ := 100000000

def fastFact : ℕ → ℕ
  | 0 => 1
  | n+1 => (n+1)*fastFact n

def quickC (n k : ℕ) : ℕ :=
  if k ≤ n then fastFact n / (fastFact k * fastFact (n-k)) else 0

/-- Integer Newton steps to suggest a square root. No convergence assumption
is used. The result is checked by squaring it below. -/
def rootGuess (A b : ℕ) : ℕ → ℕ
  | 0 => b
  | i+1 =>
      let r := rootGuess A b i
      if r = 0 then 0 else (r + A / r) / 2

/-- Lower or upper bound on the scaled square root of z/k. If the estimate
misses, fall back to a safe wide interval. -/
def rootN (z k a : ℕ) (upper : Bool) : ℕ :=
  let Z := z*digits*digits
  let r := rootGuess (Z/k) ((a+1)*digits) (if a < 10 then 8 else 5)
  if upper then
    if Z ≤ (r+1)*(r+1)*k then r+1 else (z+1)*digits
  else
    if (r-1)*(r-1)*k ≤ Z then r-1 else 0

def groupsN (a b l r t z k : ℕ) (upper : Bool) : ℕ → ℕ
  | 0 => 0
  | i+1 => groupsN a b l r t z k upper i +
      quickC a i * quickC b (t-i) * rootN (i*l*l + (t-i)*r*r + z) k a upper

def fullN (a b k : ℕ) (upper : Bool) : ℕ :=
  groupsN a b b a k 0 k upper (k+1)

def cutN (a b k : ℕ) (upper : Bool) : ℕ :=
  groupsN (a-1) (b-1) b a k 0 k upper (k+1) +
  groupsN (a-1) (b-1) b a (k-1) ((a-1)^2) k upper (k-1+1) +
  groupsN (a-1) (b-1) b a (k-1) ((b-1)^2) k upper (k-1+1) +
  groupsN (a-1) (b-1) b a (k-2) ((b-1)^2 + (a-1)^2) k upper (k-2+1)

end Six
