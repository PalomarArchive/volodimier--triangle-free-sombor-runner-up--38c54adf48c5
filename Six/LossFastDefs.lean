module
public import Six.FiniteFormsFastDefs
@[expose] public section
noncomputable section
namespace Six

def fullLossN (a b k : ℕ) : ℕ :=
  (b * quickC a k + a * quickC b k) * digits

def sideLossN (a b k : ℕ) (upper : Bool) : ℕ :=
  b * quickC (a-1) k * digits +
    quickC (a-1) (k-1) * rootN ((k-1)*b^2 + (b-1)^2) k (min a b) upper

def bothLossN (a b k : ℕ) (upper : Bool) : ℕ :=
  rootN ((b-1)^2 + (a-1)^2 + (k-2)*b^2) k (min a b) upper

def cutLossN (a b k : ℕ) (upper : Bool) : ℕ :=
  sideLossN a b k upper + sideLossN b a k upper +
   (if k = 2 then bothLossN a b k upper else
      quickC (a-1) (k-2) * bothLossN a b k upper + quickC (b-1) (k-2) * bothLossN b a k upper)

def lossN (a b k : ℕ) (deleted upper : Bool) : ℕ :=
  if deleted then cutLossN a b k upper else fullLossN a b k
end Six
