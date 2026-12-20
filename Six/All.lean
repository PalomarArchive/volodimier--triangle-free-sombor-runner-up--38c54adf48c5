module
public import Six.Bounds
public import Six.Table
public import Six.Large
public import Six.Classification

@[expose] public section
noncomputable section
namespace Six
open SimpleGraph CS

theorem criteria {n k : ℕ} (hn : 4 ≤ n) (hk : 2 ≤ k) (hkn : k ≤ n)
    {c d : Fin n → Fin 2} (hc : part c 0 = n/2) (hd : part d 0 = n/2-1)
    (x y : Fin n) (hx : c x = 0) (hy : c y = 1) : Criteria k c d x y := by
  rcases lt_or_ge n 120 with ht | ht
  · have hh := bracket_full hn hk hkn (Or.inl hc)
    have ha := bracket_full hn hk hkn (Or.inr hd)
    rw [hc] at hh
    rw [hd] at ha
    exact table_criteria hn ht hk hkn hh ha (bracket_cut hn hk hkn hc hx hy)
  exact large_criteria ht hk hkn hc hd x y hx hy

end Six
