module
public import Six.TableCheck
public import Six.FiniteFormsFast
@[expose] public section
noncomputable section
namespace Six
open SimpleGraph CS

variable {n k : ℕ}

private theorem table_scale (n k : ℕ) : (tableScale n k : ℝ) = digits * N n k := by
  rw [tableScale, Nat.cast_mul, quickC_eq]; rfl

private theorem pair_gap {d s q : ℕ} {v : ℝ} (hn : 4 ≤ n) (hs : 0 < (s:ℝ))
    (hgap : (s:ℝ)*v ≤ d) (h : 2*(n-1)*d < s*n*q) :
    v < (n:ℝ) * q / (2*((n:ℝ)-1)) := by
  have hn' : 4 ≤ (n:ℝ) := by exact_mod_cast hn
  have hp : (0:ℝ) < 2*((n:ℝ)-1) := by linarith
  have hr := (Nat.cast_lt (α:=ℝ)).mpr h
  rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub (show 1 ≤ n by omega)] at hr
  push_cast at hr
  rw [← mul_lt_mul_iff_right₀ hs, ← mul_div_assoc, lt_div_iff₀ hp]
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right hgap hp.le) (by linarith only [hr])

private theorem table_far {v : ℝ} (hn : 4 ≤ n) (hs : 0 < (tableScale n k:ℝ))
    (hgap : (tableScale n k:ℝ)*v ≤ tableGap n k) (h : farOK n k = true) :
    v < b1 n k := by
  let q := if n%2 = 0 then 4 else 6
  have hq : (q:ℝ) = h1 n := by unfold q h1; split <;> norm_num
  have hq' : 1 ≤ 4*q := by unfold q; split <;> decide
  unfold b1
  rw [← hq]
  dsimp only [farOK] at h
  by_cases hk : k = 2
  · rw [ite_eq_left hk, decide_eq_true_eq] at h
    rw [ite_eq_left hk]
    exact pair_gap hn hs hgap h
  · rw [ite_eq_right hk, decide_eq_true_eq] at h
    rw [ite_eq_right hk]
    change 4*tableGap n k < tableScale n k*(4*q-1) at h
    have hr := (Nat.cast_lt (α:=ℝ)).mpr h
    rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub hq'] at hr
    push_cast at hr
    apply (mul_lt_mul_iff_right₀ hs).mp
    linarith only [hgap,hr]

private theorem table_cycle {v : ℝ} (hn : 6 ≤ n) (hx : n ≠ 7 ∨ 5 ≤ k)
    (hs : 0 < (tableScale n k:ℝ))
    (hgap : (tableScale n k:ℝ)*v ≤ tableGap n k) (h : cycleOK n k = true) :
    v < b0 n k := by
  let p := n/2-1
  have hp : (p:ℝ) = h0 n := Nat.cast_sub (show 1 ≤ n/2 by omega) |>.trans (by rw [Nat.cast_one]; rfl)
  unfold b0
  rw [← hp]
  dsimp only [cycleOK] at h
  rw [ite_eq_left (And.intro hn hx)] at h
  by_cases hk : k = 2
  · rw [ite_eq_left hk, decide_eq_true_eq] at h
    rw [ite_eq_left hk]
    exact pair_gap (by omega) hs hgap h
  · rw [ite_eq_right hk, decide_eq_true_eq] at h
    rw [ite_eq_right hk, red_turan_product]
    change 4*n*tableGap n k < tableScale n k*(4*n*p+4*((n/2)*(n/2+n%2)-p)-n) at h
    have hpa : p ≤ (n/2)*(n/2+n%2) :=
      le_trans (Nat.sub_le _ _) (Nat.le_mul_of_pos_right _ (by omega))
    have hpb : n ≤ 4*n*p + 4*((n/2)*(n/2+n%2)-p) := by
      have := Nat.le_mul_of_pos_right (4*n) (show 0 < p by unfold p; omega)
      omega
    have hr := (Nat.cast_lt (α:=ℝ)).mpr h
    rw [Nat.cast_mul, Nat.cast_mul (tableScale n k), Nat.cast_sub hpb,
      Nat.cast_add, Nat.cast_mul 4, Nat.cast_mul 4, Nat.cast_sub hpa] at hr
    push_cast at hr
    have pn : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
    apply (mul_lt_mul_iff_right₀ pn).mp
    rw [mul_sub, mul_add, mul_div_cancel₀ _ pn.ne']
    apply (mul_lt_mul_iff_right₀ hs).mp
    linarith only [mul_le_mul_of_nonneg_left hgap pn.le,hr]

/-- The finite table gives strict real inequalities after undoing the
common positive normalization. This step also checks each special case. -/
theorem table_criteria (hn : 4 ≤ n) (hmax : n < 120) (hk : 2 ≤ k) (hkn : k ≤ n)
    {c d : Fin n → Fin 2} {x y : Fin n}
    (ht : Bracket n k (topN n k) (f (multi c) k))
    (ha : Bracket n k (moveN n k) (f (multi d) k))
    (he : Bracket n k (eraseN n k) (f (cut c x y) k)) :
    Criteria k c d x y := by
  have H := finite_table hn hmax hk hkn
  simp only [entryOK, Bool.and_eq_true] at H
  obtain ⟨⟨⟨⟨hfar,hcy⟩,hpr⟩,hsev⟩,hfiv⟩ := H
  have hs : (0:ℝ) < tableScale n k := by
    rw [table_scale, N]
    exact mul_pos (by exact_mod_cast (show 0 < digits by decide))
      (by exact_mod_cast Nat.choose_pos hkn)
  have pn : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  simp only [Bracket, ← table_scale n k] at ht ha he
  have hgap : (tableScale n k:ℝ) * (n * (f (multi c) k - f (multi d) k)) ≤ tableGap n k := by
    have H' : topN n k true ≤ tableGap n k + moveN n k false := by unfold tableGap; omega
    have hr := (Nat.cast_le (α:=ℝ)).mpr H'
    rw [Nat.cast_add] at hr
    linarith only [hr,ht.2,ha.1]
  refine ⟨table_far hn hs hgap hfar, fun h6 hx => table_cycle h6 hx hs hgap hcy,
    ?_, ?_, ?_, ?_⟩
  · intro hn5 hw
    unfold moveWins at hw
    rw [prizeOK,ite_eq_left hw,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq,
      decide_eq_true_eq,decide_eq_true_eq] at hpr
    have hlt := hpr.resolve_left (by omega)
    apply (mul_lt_mul_iff_right₀ pn).mp
    apply (mul_lt_mul_iff_right₀ hs).mp
    exact lt_of_le_of_lt he.2 (lt_of_lt_of_le (Nat.cast_lt.mpr hlt) ha.1)
  · intro hw
    unfold moveWins at hw
    rw [prizeOK,ite_eq_right hw,decide_eq_true_eq] at hpr
    apply (mul_lt_mul_iff_right₀ pn).mp
    apply (mul_lt_mul_iff_right₀ hs).mp
    exact lt_of_le_of_lt ha.2 (lt_of_lt_of_le (Nat.cast_lt.mpr hpr) he.1)
  · intro hn7 hk4
    rw [sevenOK,ite_eq_left (And.intro hn7 hk4),decide_eq_true_eq] at hsev
    have hr := (Nat.cast_lt (α:=ℝ)).mpr hsev
    apply (mul_lt_mul_iff_right₀ pn).mp
    apply (mul_lt_mul_iff_right₀ hs).mp
    by_cases h2 : k = 2
    · rw [ite_eq_left h2] at hr ⊢
      push_cast at hr
      linarith only [hr,ha.1]
    by_cases h3 : k = 3
    · rw [ite_eq_right h2,ite_eq_left h3] at hr ⊢
      push_cast at hr
      linarith only [hr,ha.1]
    rw [ite_eq_right h2,ite_eq_right h3] at hr ⊢
    push_cast at hr
    linarith only [hr,ha.1]
  · intro hn5
    rw [fiveOK,ite_eq_left hn5] at hfiv
    refine ⟨?_,?_,?_⟩
    · intro hk3
      rw [ite_eq_left hk3,decide_eq_true_eq] at hfiv
      apply (mul_lt_mul_iff_right₀ pn).mp
      apply (mul_lt_mul_iff_right₀ hs).mp
      rw [mul_one, ← Nat.cast_mul]
      exact lt_of_lt_of_le (Nat.cast_lt.mpr hfiv) ha.1
    · intro hk4
      rw [ite_eq_right (by omega : ¬k ≤ 3),ite_eq_left hk4,Bool.and_eq_true,decide_eq_true_eq,
        decide_eq_true_eq] at hfiv
      have hr := (Nat.cast_lt (α:=ℝ)).mpr hfiv.1
      have hr' := (Nat.cast_lt (α:=ℝ)).mpr hfiv.2
      push_cast at hr hr'
      constructor
      · apply (mul_lt_mul_iff_right₀ pn).mp
        apply (mul_lt_mul_iff_right₀ hs).mp
        linarith only [hr,ha.2]
      · apply (mul_lt_mul_iff_right₀ pn).mp
        apply (mul_lt_mul_iff_right₀ hs).mp
        linarith only [hr',he.2]
    · intro hk5
      rw [ite_eq_right (by omega : ¬k ≤ 3),ite_eq_right (by omega : ¬k = 4),
        decide_eq_true_eq] at hfiv
      have hr := (Nat.cast_lt (α:=ℝ)).mpr hfiv
      push_cast at hr
      apply (mul_lt_mul_iff_right₀ pn).mp
      apply (mul_lt_mul_iff_right₀ hs).mp
      linarith only [hr,he.1]

end Six
