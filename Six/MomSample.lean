module
public import Six.Basic

/-!
Sample first and second moments for uniform subsets, counting each ordered
pair with the correct multiplicity on and off the diagonal.
-/

@[expose] public section
noncomputable section
namespace Six
open Finset CS

variable {n k : ℕ}

private lemma choose_reduce (hn : 1 ≤ n) (hk : 1 ≤ k) :
    (n:ℝ) * N (n-1) (k-1) = (k:ℝ) * N n k := by
  have h := Nat.add_one_mul_choose_eq (n-1) (k-1)
  rw [Nat.sub_add_cancel hn, Nat.sub_add_cancel hk, mul_comm _ k] at h
  unfold N
  exact_mod_cast h

private lemma one_count (hk : 2 ≤ k) (v : Fin n) (w : ℝ) :
    (∑ s ∈ (univ : Finset (Fin n)).powersetCard k, if v ∈ s then w else 0) =
      N (n-1) (k-1) * w := by
  have h := card_filter_powersetCard_subset {v} univ k (subset_univ _)
    (by rw [card_singleton]; omega)
  simp only [singleton_subset_iff, card_singleton, card_univ, Fintype.card_fin] at h
  rw [← sum_filter, sum_const, nsmul_eq_mul, h]
  rfl

private lemma two_count (hk : 2 ≤ k) (v w : Fin n) (z : ℝ) :
    (∑ s ∈ (univ : Finset (Fin n)).powersetCard k, if v ∈ s ∧ w ∈ s then z else 0) =
      (if w = v then (N (n-1) (k-1) - N (n-2) (k-2)) * z else 0) +
      N (n-2) (k-2) * z := by
  by_cases hvw : w = v
  · subst w
    simp only [and_self, one_count hk, ite_true]
    ring
  have h := card_filter_powersetCard_subset {v,w} univ k (subset_univ _)
    (by rw [card_pair (Ne.symm hvw)]; exact hk)
  simp only [insert_subset_iff, singleton_subset_iff, card_pair (Ne.symm hvw), card_univ,
    Fintype.card_fin] at h
  rw [ite_eq_right hvw, zero_add, ← sum_filter, sum_const, nsmul_eq_mul, h]
  rfl

private lemma sample_raw (hk : 2 ≤ k) (a : Fin n → ℝ) :
    (∑ s ∈ (univ : Finset (Fin n)).powersetCard k, ∑ v ∈ s, a v) =
      N (n-1) (k-1) * ∑ v, a v := by
  calc
    _ = ∑ s ∈ (univ : Finset (Fin n)).powersetCard k, ∑ v, if v ∈ s then a v else 0 := by
      exact sum_congr rfl fun s _ => by rw [sum_ite_mem, univ_inter]
    _ = _ := by
      rw [sum_comm, mul_sum]
      exact sum_congr rfl fun v _ => one_count hk v _

private lemma sample_sq_raw (hk : 2 ≤ k) (a : Fin n → ℝ) :
    (∑ s ∈ (univ : Finset (Fin n)).powersetCard k, (∑ v ∈ s, a v)^2) =
      (N (n-1) (k-1) - N (n-2) (k-2)) * (∑ v, (a v)^2) +
      N (n-2) (k-2) * (∑ v, a v)^2 := by
  let S := (univ : Finset (Fin n)).powersetCard k
  calc
    _ = ∑ s ∈ S, ∑ v, ∑ w, if v ∈ s ∧ w ∈ s then a v * a w else 0 := by
      refine sum_congr rfl fun s _ => ?_
      rw [sq, sum_mul, ← univ_inter s, ← sum_ite_mem]
      simp only [univ_inter]
      apply sum_congr rfl
      intro v _
      by_cases hv : v ∈ s
      · simp only [hv, true_and, ite_true, sum_ite_mem, univ_inter, mul_sum]
      simp [hv]
    _ = ∑ v, ∑ w, ∑ s ∈ S, if v ∈ s ∧ w ∈ s then a v * a w else 0 := by
      rw [sum_comm]
      exact sum_congr rfl fun v _ => sum_comm
    _ = _ := by
      dsimp only [S]
      simp_rw [two_count hk, sum_add_distrib, sum_ite_eq', mem_univ, ite_true,
        ← mul_sum, ← sum_mul, ← sq]

theorem sample_moment (hk : 2 ≤ k) (hkn : k ≤ n) (a : Fin n → ℝ) :
    (n:ℝ) * (∑ s ∈ (univ : Finset (Fin n)).powersetCard k, (∑ v ∈ s, a v) / k) =
      N n k * ∑ v, a v := by
  have kp : 0 < (k:ℝ) := by exact_mod_cast (show 0 < k by omega)
  simp_rw [div_eq_mul_inv]
  rw [← sum_mul, ← div_eq_mul_inv, sample_raw hk, ← mul_div_assoc, ← mul_assoc, choose_reduce (by omega) (by omega)]
  field_simp

theorem sample_second (hk : 2 ≤ k) (hkn : k ≤ n) (a : Fin n → ℝ) :
    (n:ℝ) * (n-1:ℝ) * k *
      (∑ s ∈ (univ : Finset (Fin n)).powersetCard k, ((∑ v ∈ s, a v) / k)^2) =
      N n k * (((n:ℝ)-k)*(∑ v, (a v)^2) + (k-1:ℝ)*(∑ v, a v)^2) := by
  have kp : 0 < (k:ℝ) := by exact_mod_cast (show 0 < k by omega)
  have hc := choose_reduce (n:=n) (k:=k) (by omega) (by omega)
  have hd := choose_reduce (n:=n-1) (k:=k-1) (by omega) (by omega)
  rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_sub (by omega : 1 ≤ k),
    Nat.cast_one, Nat.sub_sub, Nat.sub_sub] at hd
  norm_num at hd
  simp_rw [div_pow]
  simp_rw [div_eq_mul_inv]
  rw [← sum_mul, ← div_eq_mul_inv, sample_sq_raw hk, ← mul_div_assoc, div_eq_iff (by positivity)]
  linear_combination
    (k:ℝ) * (((n:ℝ)-k)*(∑ v, (a v)^2) + (k-1:ℝ)*(∑ v, a v)^2) * hc +
      (n:ℝ)*(k:ℝ)*((∑ v, a v)^2 - (∑ v, (a v)^2)) * hd

end Six
