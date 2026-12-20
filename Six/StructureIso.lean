module
public import Six.Basic

/-!
Two nearly balanced bipartitions. The isomorphism for one missing edge must
also identify its two endpoints. First match the colours and then swap
within each of the two classes.
-/

@[expose] public section
noncomputable section
namespace Six
open Finset CS SimpleGraph

variable {n : ℕ}

private lemma sum_sizes (c : Fin n → Fin 2) : part c 0 + part c 1 = n := by
  simpa only [Fintype.card_fin] using parts_two c

private lemma colour_exists (a : ℕ) (ha : a ≤ n) :
    ∃ c : Fin n → Fin 2, part c 0 = a := by
  obtain ⟨s, _, hs⟩ := exists_subset_card_eq
    (show a ≤ #(univ : Finset (Fin n)) by simpa using ha)
  let c : Fin n → Fin 2 := fun v => if v ∈ s then 0 else 1
  have he : univ.filter (fun v => c v = 0) = s := by
    ext v
    simp [c]
  exact ⟨c, by rw [part, he, hs]⟩

private lemma vertex {c : Fin n → Fin 2} {i : Fin 2} (h : 0 < part c i) :
    ∃ x, c x = i := by
  obtain ⟨x, hx⟩ := card_pos.mp h
  exact ⟨x, (mem_filter.mp hx).2⟩

/-- Both shapes exist, with the smaller class named zero. -/
theorem exists_parts (hn : 4 ≤ n) :
    ∃ (c d : Fin n → Fin 2) (x y : Fin n), part c 0 = n/2 ∧ part d 0 = n/2-1 ∧
      c x = 0 ∧ c y = 1 := by
  obtain ⟨c, hc⟩ := colour_exists (n/2) (show n/2 ≤ n by omega)
  obtain ⟨d, hd⟩ := colour_exists (n/2-1) (show n/2-1 ≤ n by omega)
  have := sum_sizes c
  obtain ⟨x, hx⟩ := vertex (show 0 < part c 0 by omega)
  obtain ⟨y, hy⟩ := vertex (show 0 < part c 1 by omega)
  exact ⟨c, d, x, y, hc, hd, hx, hy⟩

private lemma colour_perm {c d : Fin n → Fin 2} (h : part c 0 = part d 0) :
    ∃ e : Equiv.Perm (Fin n), ∀ v, d (e v) = c v := by
  have eq (i : Fin 2) :
      Fintype.card {v // c v = i} = Fintype.card {v // d v = i} := by
    rw [Fintype.card_subtype, Fintype.card_subtype]
    change part c i = part d i
    have := sum_sizes c
    have := sum_sizes d
    fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one] <;> omega
  let e (i : Fin 2) := Fintype.equivOfCardEq (eq i)
  exact ⟨Equiv.ofFiberEquiv e, Equiv.ofFiberEquiv_map e⟩

theorem same_sizes_iso {c d : Fin n → Fin 2} (h : part c 0 = part d 0) :
    Nonempty (multi c ≃g multi d) := by
  obtain ⟨e, he⟩ := colour_perm h
  refine ⟨⟨e, ?_⟩⟩
  intro v w
  change d (e v) ≠ d (e w) ↔ c v ≠ c w
  rw [he, he]

/-- Orient the residue classes of the standard Turán graph by size. -/
theorem balanced_iso {c : Fin n → Fin 2} (hc : part c 0 = n/2) :
    Nonempty (multi c ≃g turanGraph n 2) := by
  let d := colors n 2 (by decide)
  have h := colors_balanced n 2 (by decide)
  have h0 : part d 0 ≤ part d 1 + 1 := h 0 1
  have h1 : part d 1 ≤ part d 0 + 1 := h 1 0
  have := sum_sizes d
  rw [← turan_colors n 2 (by decide)]
  by_cases hd : part d 0 = n/2
  · exact same_sizes_iso (hc.trans hd.symm)
  let a := fun v => Equiv.swap (0 : Fin 2) 1 (d v)
  have ha : part a 0 = part d 1 := by
    unfold part a
    congr 1
    refine filter_congr fun v _ => ?_
    exact (show ∀ i : Fin 2, Equiv.swap 0 1 i = 0 ↔ i = 1 by decide) (d v)
  have he : multi a = multi d := by
    ext v w
    exact not_congr (Equiv.swap (0 : Fin 2) 1).apply_eq_iff_eq
  change Nonempty (multi c ≃g multi d)
  rw [← he]
  exact same_sizes_iso (by omega)

private lemma swap_same {c : Fin n → Fin 2} {v w : Fin n} (h : c v = c w)
    (u : Fin n) : c (Equiv.swap v w u) = c u := by
  rw [Equiv.swap_apply_def]
  split_ifs with h₁ h₂
  · rw [h₁, h]
  · rw [h₂, h]
  · rfl

theorem same_cut_iso {b c : Fin n → Fin 2} {v w x y : Fin n} (h : part b 0 = part c 0)
    (hv : b v = 0) (hw : b w = 1) (hx : c x = 0) (hy : c y = 1) :
    Nonempty (cut b v w ≃g cut c x y) := by
  obtain ⟨a, ha⟩ := colour_perm h
  have hvx := (ha v).trans (hv.trans hx.symm)
  have hwy := (ha w).trans (hw.trans hy.symm)
  let e := (a.trans (Equiv.swap (a v) x)).trans (Equiv.swap (a w) y)
  have he (z : Fin n) : c (e z) = b z := by
    simp only [e, Equiv.trans_apply, swap_same hwy, swap_same hvx, ha]
  have hev : e v = x := by
    have hxw : x ≠ a w := fun heq => by
      have := congrArg c heq
      rw [hx, ha, hw] at this
      contradiction
    have hxy : x ≠ y := fun heq => by
      have := congrArg c heq
      rw [hx, hy] at this
      contradiction
    simp only [e, Equiv.trans_apply, Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne hxw hxy]
  have hew : e w = y := by
    have hwv : a w ≠ a v := fun heq => by
      have := congrArg c heq
      rw [ha, ha, hw, hv] at this
      contradiction
    have hwx : a w ≠ x := fun heq => by
      have := congrArg c heq
      rw [ha, hw, hx] at this
      contradiction
    simp only [e, Equiv.trans_apply, Equiv.swap_apply_of_ne_of_ne hwv hwx, Equiv.swap_apply_left]
  refine ⟨⟨e, ?_⟩⟩
  intro i j
  rw [← hev, ← hew]
  simp only [cut, sdiff_adj, multi, edge_adj, he, e.apply_eq_iff_eq, ne_eq]

/-- Each construction gives a genuine triangle-free competitor. -/
theorem candidates (hn : 4 ≤ n) {c d : Fin n → Fin 2} (hc : part c 0 = n/2)
    (hd : part d 0 = n/2-1) (x y : Fin n) (hx : c x = 0) (hy : c y = 1) :
    (multi d).CliqueFree 3 ∧ ¬ Nonempty (multi d ≃g turanGraph n 2) ∧
      (cut c x y).CliqueFree 3 ∧ ¬ Nonempty (cut c x y ≃g turanGraph n 2) := by
  have hdcol : (multi d).Colorable 2 := ⟨Coloring.mk d (fun h => h)⟩
  have hccol : (cut c x y).Colorable 2 := ⟨Coloring.mk c (fun h => h.1)⟩
  have hT := edges_iso (balanced_iso hc).some
  refine ⟨hdcol.cliqueFree (by decide), ?_, hccol.cliqueFree (by decide), ?_⟩
  · rintro ⟨e⟩
    have h := (edges_iso e).trans hT.symm
    rw [edges_multi_two, edges_multi_two] at h
    have sz := sum_sizes c
    have sz' := sum_sizes d
    have e₀ : (part c 0 : ℝ) = part d 0 + 1 := by exact_mod_cast (show part c 0 = part d 0 + 1 by omega)
    have e₁ : (part d 1 : ℝ) = part c 1 + 1 := by exact_mod_cast (show part d 1 = part c 1 + 1 by omega)
    have lt : (part d 0 : ℝ) < part c 1 := by exact_mod_cast (show part d 0 < part c 1 by omega)
    rw [e₀, e₁] at h
    linarith
  · rintro ⟨e⟩
    have h := (edges_iso e).trans hT.symm
    have hxy : (multi c).Adj x y := by
      change c x ≠ c y
      rw [hx, hy]
      decide
    have hlt : cut c x y < multi c := by
      refine lt_of_le_not_ge (fun _ _ h => h.1) ?_
      intro le
      exact (le hxy).2 ((edge_adj _ _ _ _).mpr ⟨Or.inl ⟨rfl, rfl⟩, hxy.ne⟩)
    have lt : edges (cut c x y) < edges (multi c) := by
      unfold edges
      exact_mod_cast card_lt_card (edgeFinset_ssubset_edgeFinset.mpr hlt)
    exact lt.ne h

end Six
