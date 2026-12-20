module
public import Six.TableDefs
@[expose] public section
noncomputable section
namespace Six

private theorem row_true {n t k : ℕ} (h : rowOK n t = true)
    (hk : 2 ≤ k) (hkt : k ≤ t) : entryOK n k = true := by
  induction t with
  | zero => omega
  | succ t ih =>
    rw [rowOK, ite_eq_left (show 1 ≤ t by omega), Bool.and_eq_true] at h
    rcases Nat.eq_or_lt_of_le hkt with hkt | hkt
    · exact hkt.symm ▸ h.1
    · exact ih h.2 (by omega)

private theorem block_true {lo t n : ℕ} (h : blockOK lo t = true)
    (hl : lo ≤ n) (hu : n < lo + t) : rowOK n n = true := by
  induction t with
  | zero => omega
  | succ t ih =>
    rw [blockOK, Bool.and_eq_true] at h
    by_cases hn : n = lo + t
    · rw [hn]; exact h.1
    · exact ih h.2 (by omega)

/- Every block is checked by reduction in the kernel. Smaller blocks limit
the size of each computation during replay. -/
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem block1 : blockOK 4 26 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem block2 : blockOK 30 20 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem block3 : blockOK 50 20 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem block4 : blockOK 70 20 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem block5 : blockOK 90 10 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem block6 : blockOK 100 10 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem block7 : blockOK 110 10 = true := by decide +kernel

/-- All 7,018 admissible pairs of n and k up to n = 119. -/
theorem finite_table {n k : ℕ} (hn : 4 ≤ n) (hmax : n < 120) (hk : 2 ≤ k)
    (hkn : k ≤ n) : entryOK n k = true := by
  refine row_true ?_ hk hkn
  by_cases h : n < 30
  · exact block_true block1 hn (by omega)
  by_cases h' : n < 50
  · exact block_true block2 (by omega) (by omega)
  by_cases h'' : n < 70
  · exact block_true block3 (by omega) (by omega)
  by_cases h3 : n < 90
  · exact block_true block4 (by omega) (by omega)
  by_cases h4 : n < 100
  · exact block_true block5 (by omega) (by omega)
  by_cases h5 : n < 110
  · exact block_true block6 (by omega) (by omega)
  exact block_true block7 (by omega) (by omega)

end Six
