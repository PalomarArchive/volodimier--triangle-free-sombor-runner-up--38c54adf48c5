module
public import Six.Basic
@[expose] public section
noncomputable section
namespace Six
open Finset

/-- Total root mean square contribution of groups with t ordinary vertices
and a fixed additional squared-degree sum z. The two pools of ordinary
vertices have sizes a and b and respective degrees l and r. -/
def groups (a b l r t z k : ℕ) : ℝ :=
  ∑ i ∈ range (t + 1), ↑(a.choose i * b.choose (t-i) : ℕ) *
    Real.sqrt ((↑(i*l^2 + (t-i)*r^2 + z : ℕ) : ℝ) / k)

/-- All k-sets of a complete bipartite graph. -/
def fullU (a b k : ℕ) : ℝ := groups a b b a k 0 k

/-- All k-sets after an edge deletion, split by the inclusion of its
two endpoints in order neither, right only, left only, both. -/
def cutU (a b k : ℕ) : ℝ :=
  groups (a-1) (b-1) b a k 0 k +
  groups (a-1) (b-1) b a (k-1) ((a-1)^2) k +
  groups (a-1) (b-1) b a (k-1) ((b-1)^2) k +
  groups (a-1) (b-1) b a (k-2) ((b-1)^2 + (a-1)^2) k

end Six
