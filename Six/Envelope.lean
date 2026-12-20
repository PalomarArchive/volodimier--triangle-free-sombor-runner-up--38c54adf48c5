module
public import Six.MomValues
public import Six.FiniteFormsFastDefs

/-! A rational enclosure for n times the mean over all groups.
Here p and q are the first two centered moments multiplied by −4 and 16.
The degree deviation is at most s/2. All division in the executable
expressions is Euclidean, with explicit outward rounding. -/

@[expose] public section
noncomputable section
namespace Six
open Finset CS SimpleGraph

def numOne (n r : ℕ) (del : Bool) : ℕ :=
  n*r^2 + if del then 8*(n-1) else 0
def numTwo (n r : ℕ) (del : Bool) : ℕ :=
  n*r^2*(4*n^2-3*r^2) + if del then 32*(n-1)^2-48*(n-1)*r^2 else 0

def boundN (n k p q s : ℕ) (upper : Bool) : ℕ :=
  let X := digits * quickC n k
  let B := (n-k)*q + (k-1)*p^2
  let t := if upper then 2*n+s else 2*n-s
  let hi := X*(2*n^3-p)/(4*n)
  let lo := X*B/(4*n*(n-1)*k*t^2)
  if upper then hi+1-lo else hi-(lo+1)

def approxN (n k r : ℕ) (del upper : Bool) : ℕ :=
  boundN n k (numOne n r del) (numTwo n r del) (if del then r+2 else r) upper

private theorem floor_bounds (a b : ℕ) (hb : 0 < b) :
    ((a/b:ℕ):ℝ) ≤ (a:ℝ)/b ∧ (a:ℝ)/b ≤ ((a/b:ℕ):ℝ)+1 := by
  have hb' : (0:ℝ) < b := by exact_mod_cast hb
  rw [le_div_iff₀ hb', div_le_iff₀ hb']
  constructor
  · exact_mod_cast Nat.div_mul_le_self a b
  · exact_mod_cast le_of_lt (Nat.lt_mul_div_succ a hb |>.trans_eq (mul_comm _ _))

variable {n k : ℕ}
theorem envelope (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hn : 4 ≤ n) (hk : 2 ≤ k) (hkn : k ≤ n) (p q s : ℕ)
    (hs : s ≤ n) (hp : p ≤ 2*n^3)
    (h1 : (p:ℝ) = -4*momOne G) (h2 : (q:ℝ) = 16*momTwo G)
    (h3 : ∀ v, (n:ℝ)/2-s/2 ≤ G.degree v ∧ (G.degree v:ℝ) ≤ (n:ℝ)/2+s/2) :
    let Y := ((digits * quickC n k : ℕ):ℝ) * (n * u G k)
    (boundN n k p q s false:ℝ) ≤ Y ∧ Y ≤ boundN n k p q s true := by
  let X := digits*quickC n k
  let B := (n-k)*q + (k-1)*p^2
  have pn : (4:ℝ) ≤ n := by exact_mod_cast hn
  have pk : (2:ℝ) ≤ k := by exact_mod_cast hk
  have ps : (s:ℝ) ≤ n := by exact_mod_cast hs
  have he := momErr_bounds G (w:=(s:ℝ)/2) (by positivity) (by linarith) h3 hk hkn
  dsimp only at he
  have hB : (B:ℝ) = 16 * (((n:ℝ)-k)*momTwo G + (k-1:ℝ)*(momOne G)^2) := by
    unfold B
    rw [Nat.cast_add,Nat.cast_mul,Nat.cast_sub hkn,Nat.cast_mul,
       Nat.cast_sub (show 1 ≤ k by omega), Nat.cast_pow, h1,h2, Nat.cast_one]
    ring
  have htop : (↑(X*(2*n^3-p):ℕ):ℝ) / ↑(4*n:ℕ) =
      (X:ℝ)*(n*u G k + momErr G k) := by
    rw [div_eq_iff (by positivity), Nat.cast_mul, Nat.cast_sub hp, h1]
    push_cast
    linear_combination -4*(X:ℝ)*mom_identity G hk hkn
  have hnn : 0 ≤ (X:ℝ)*(n*u G k) := by
    unfold u N weight
    positivity
  have hbase := floor_bounds (X*(2*n^3-p)) (4*n) (by omega)
  rw [htop] at hbase
  let L := 4*n*(n-1)*k*(2*n-s)^2
  let H := 4*n*(n-1)*k*(2*n+s)^2
  have pL : 0 < L := by
    have h : 0 < 2*n-s := by omega
    have : 0 < n-1 := by omega
    unfold L
    positivity
  have pH : 0 < H := by
    have : 0 < n-1 := by omega
    unfold H
    positivity
  have heL : (X:ℝ)*momErr G k ≤ (↑(X*B:ℕ):ℝ) / L := by
    rw [le_div_iff₀ (by exact_mod_cast pL), Nat.cast_mul X B, hB]
    unfold L
    simp only [Nat.cast_mul,Nat.cast_sub (show 1≤n by omega),Nat.cast_pow,
      Nat.cast_sub (show s ≤ 2*n by omega),Nat.cast_ofNat,Nat.cast_one]
    linear_combination 16*(X:ℝ)*he.1
  have heH : (↑(X*B:ℕ):ℝ) / H ≤ (X:ℝ)*momErr G k := by
    rw [div_le_iff₀ (by exact_mod_cast pH), Nat.cast_mul X B, hB]
    unfold H
    simp only [Nat.cast_mul,Nat.cast_sub (show 1≤n by omega),Nat.cast_pow,
      Nat.cast_add,Nat.cast_ofNat,Nat.cast_one]
    linear_combination 16*(X:ℝ)*he.2
  have hl := heL.trans (floor_bounds (X*B) L pL).2
  have hu := (floor_bounds (X*B) H pH).1.trans heH
  change (↑(X*(2*n^3-p)/(4*n)-(X*B/L+1):ℕ):ℝ) ≤ (X:ℝ)*(n*u G k) ∧
    (X:ℝ)*(n*u G k) ≤ (↑(X*(2*n^3-p)/(4*n)+1-X*B/H:ℕ):ℝ)
  constructor
  · by_cases h : X*B/L+1 ≤ X*(2*n^3-p)/(4*n)
    · rw [Nat.cast_sub h, Nat.cast_add,Nat.cast_one]
      linarith only [hbase.1,hl]
    · rw [Nat.sub_eq_zero_of_le (by omega : X*(2*n^3-p)/(4*n) ≤ X*B/L+1),Nat.cast_zero]
      exact hnn
  · have h : X*B/H ≤ X*(2*n^3-p)/(4*n)+1 := by
      apply (Nat.cast_le (α:=ℝ)).mp
      rw [Nat.cast_add,Nat.cast_one]
      linarith only [hbase.2,hu,hnn]
    rw [Nat.cast_sub h,Nat.cast_add,Nat.cast_one]
    linarith only [hbase.2,hu]

end Six
