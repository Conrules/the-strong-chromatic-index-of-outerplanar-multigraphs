import OuterplanarStrong.CycleMatching

namespace OuterplanarStrong.CycleModel

open CycleIndex RelationColoring

universe u
variable {A : Type u} {n : Nat}

private theorem four_colors_of_distinct_roots (hn : 3 ≤ n) (hn5 : n ≠ 5)
    {a b : Mark n} (hroot : a.root ≠ b.root) (h : Conflict a b) :
    colorFour a.root ≠ colorFour b.root := by
  intro he
  rcases root_span_of_conflict h with hr | hr | hr | hr | hr
  · rw [hr] at he
    have hc := colorFour_ne_next_next hn hn5 (prev (prev a.root))
    simp only [next_prev] at hc
    exact hc he.symm
  · rw [hr] at he
    have hc := colorFour_ne_next hn hn5 (prev a.root)
    simp only [next_prev] at hc
    exact hc he.symm
  · exact hroot hr.symm
  · rw [hr] at he
    exact colorFour_ne_next hn hn5 a.root he
  · rw [hr] at he
    exact colorFour_ne_next_next hn hn5 a.root he

private theorem colorable_degreeThree_other (mark : A → Mark n) (l : List A)
    (hn : 3 ≤ n) (hn5 : n ≠ 5) (hl : l.Nodup)
    (hArc : ∀ i, 0 < multiplicity mark l i) (hd : ∀ i, degree mark l i ≤ 3) :
    Colorable (fun e f => Conflict (mark e) (mark f)) l 7 := by
  obtain ⟨rep,hrep⟩ := exists_arc_representatives mark l hArc
  let P (e : A) := ∃ i, rep i = e
  have hc₁ : Colorable (fun e f => Conflict (mark e) (mark f)) (select l P) 4 := by
    refine ⟨fun e => (colorFour (mark e).root).val, fun e _ => (colorFour (mark e).root).isLt, ?_⟩
    intro e he f hf hne hconf hc
    have hroots : (mark e).root ≠ (mark f).root := by
      intro hr
      obtain ⟨i,rfl⟩ := (mem_select.mp he).2
      obtain ⟨j,rfl⟩ := (mem_select.mp hf).2
      have heq : i = j := (hrep i).2.1.symm.trans (hr.trans (hrep j).2.1)
      exact hne (congrArg rep heq)
    exact four_colors_of_distinct_roots hn hn5 hroots hconf (Fin.eq_of_val_eq hc)
  have hc₂ : Colorable (fun e f => Conflict (mark e) (mark f))
      (select l (fun e => ¬P e)) 3 := by
    apply matching_colorable mark _ (select_nodup hl _)
    intro i
    have hne : prev i ≠ i := by
      intro h
      exact next_ne_self (by omega) i (by simpa only [next_prev] using congrArg next h.symm)
    have hRepNe := (reps_injective mark (fun j => (hrep j).2)).ne hne
    have hp₁ : rep (prev i) ∈ select l P := mem_select.mpr ⟨(hrep _).1,prev i,rfl⟩
    have hp₂ : rep i ∈ select l P := mem_select.mpr ⟨(hrep _).1,i,rfl⟩
    have hh₁ : (mark (rep (prev i))).Has i := by
      have h := has_of_inArc_next mark (hrep (prev i)).2
      simpa only [next_prev] using h
    have hh₂ : (mark (rep i)).Has i := has_of_inArc_root mark (hrep i).2
    have hcount : 2 ≤ degree mark (select l P) i := by
      by_cases h : degree mark (select l P) i ≤ 1
      · exact (hRepNe (eq_of_tally_le_one h hp₁ hh₁ hp₂ hh₂)).elim
      · omega
    have hsplit := tally_split l (fun e => (mark e).Has i) P
    change degree mark l i = degree mark (select l P) i +
      degree mark (select l (fun e => ¬ P e)) i at hsplit
    have hd' := hd i
    omega
  exact colorable_of_partition l P hc₁ hc₂

private theorem fin_five_cases (i : Fin 5) :
    i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 := by
  have hi := i.isLt
  have h : i.val = 0 ∨ i.val = 1 ∨ i.val = 2 ∨ i.val = 3 ∨ i.val = 4 := by omega
  rcases h with h | h | h | h | h
  · exact Or.inl (Fin.eq_of_val_eq h)
  · exact Or.inr (Or.inl (Fin.eq_of_val_eq h))
  · exact Or.inr (Or.inr (Or.inl (Fin.eq_of_val_eq h)))
  · exact Or.inr (Or.inr (Or.inr (Or.inl (Fin.eq_of_val_eq h))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Fin.eq_of_val_eq h))))

private theorem arc_count_le_seven (mark : A → Mark 5) (l : List A)
    (hd : ∀ i, degree mark l i ≤ 3) :
    (select l (fun e => (mark e).arc = true)).length ≤ 7 := by
  let Ps := [InArc mark 0,InArc mark 1,InArc mark 2,InArc mark 3,InArc mark 4]
  have ht := tally_cover l Ps (P := fun e => (mark e).arc = true) (by
    intro e _ he
    refine ⟨InArc mark (mark e).root, ?_, rfl, he⟩
    rcases fin_five_cases (mark e).root with hh | hh | hh | hh | hh <;> simp [Ps,hh])
  have hm (i : Fin 5) : multiplicity mark l (prev i) + multiplicity mark l i ≤ 3 := by
    have h := hd i
    rw [degree_eq mark (by decide)] at h
    omega
  have h0 := hm 0
  have h1 := hm 1
  have h2 := hm 2
  have h3 := hm 3
  have h4 := hm 4
  change multiplicity mark l 4 + multiplicity mark l 0 ≤ 3 at h0
  change multiplicity mark l 0 + multiplicity mark l 1 ≤ 3 at h1
  change multiplicity mark l 1 + multiplicity mark l 2 ≤ 3 at h2
  change multiplicity mark l 2 + multiplicity mark l 3 ≤ 3 at h3
  change multiplicity mark l 3 + multiplicity mark l 4 ≤ 3 at h4
  change (select l (fun e => (mark e).arc = true)).length ≤
    multiplicity mark l 0 + (multiplicity mark l 1 + (multiplicity mark l 2 +
      (multiplicity mark l 3 + (multiplicity mark l 4 + 0)))) at ht
  omega

private theorem no_conflict_opposite_five {a b : Mark 5} (ha : a.arc = false)
    (hb : b.root = next (next a.root)) : ¬ Conflict a b := by
  intro h
  obtain ⟨i,j,hi,hj,hij⟩ := h
  have hi' : i = a.root := by simpa [Mark.Has,ha] using hi
  subst i
  have hsmall : ∀ x : Fin 5,
      (next (next x) ≠ x ∧ next (next x) ≠ prev x ∧ next (next x) ≠ next x) ∧
      (next (next (next x)) ≠ x ∧ next (next (next x)) ≠ prev x ∧
        next (next (next x)) ≠ next x) := by decide
  rcases hj with rfl | ⟨_,rfl⟩
  · rw [hb] at hij
    exact hij.elim (hsmall _).1.1 (fun h => h.elim (hsmall _).1.2.1 (hsmall _).1.2.2)
  · rw [hb] at hij
    exact hij.elim (hsmall _).2.1 (fun h => h.elim (hsmall _).2.2.1 (hsmall _).2.2.2)

private theorem idxOf_injective_on_list [BEq A] [LawfulBEq A] {l : List A} {a b : A}
    (ha : a ∈ l) (hb : b ∈ l) : l.idxOf a = l.idxOf b → a = b := by
  intro h
  have hla := List.idxOf_lt_length_of_mem ha
  have hlb := List.idxOf_lt_length_of_mem hb
  have he := congrArg (fun i => l[i]?) h
  rw [List.getElem?_eq_getElem hla, List.getElem?_eq_getElem hlb] at he
  simpa only [List.getElem_idxOf, Option.some.injEq] using he

theorem colorable_degreeThree_five (mark : A → Mark 5) (l : List A)
    (hArc : ∀ i, 0 < multiplicity mark l i) (hd : ∀ i, degree mark l i ≤ 3) :
    Colorable (fun e f => Conflict (mark e) (mark f)) l 7 := by
  classical
  obtain ⟨rep,hrep⟩ := exists_arc_representatives mark l hArc
  let arcs := select l (fun e => (mark e).arc = true)
  let host (e : A) := if (mark e).arc = true then e else rep (next (next (mark e).root))
  have hhost (e : A) (he : e ∈ l) : host e ∈ arcs := by
    unfold host arcs
    split
    · exact mem_select.mpr ⟨he,‹_›⟩
    · exact mem_select.mpr ⟨(hrep _).1,(hrep _).2.2⟩
  have harcs : arcs.length ≤ 7 := arc_count_le_seven mark l hd
  have hpend (i : Fin 5) : pendantCount mark l i ≤ 1 := by
    have h := hd i
    rw [degree_eq mark (by decide)] at h
    have hh₁ := hArc (prev i)
    have hh₂ := hArc i
    omega
  refine ⟨fun e => arcs.idxOf (host e), fun e he => Nat.lt_of_lt_of_le
    (List.idxOf_lt_length_of_mem (hhost e he)) harcs, ?_⟩
  intro e he f hf hne hconf hcolor
  have heq := idxOf_injective_on_list (hhost e he) (hhost f hf) hcolor
  cases haa : (mark e).arc <;> cases hab : (mark f).arc
  · have hhosteq : rep (next (next (mark e).root)) = rep (next (next (mark f).root)) := by
      simpa only [host,haa,hab,Bool.false_eq_true,if_false] using heq
    have hr := next_injective (next_injective ((reps_injective mark (fun i => (hrep i).2)) hhosteq))
    have hpe : Pendant mark (mark e).root e := ⟨rfl,haa⟩
    have hpf : Pendant mark (mark e).root f := ⟨hr.symm,hab⟩
    exact hne (eq_of_tally_le_one (hpend _) he hpe hf hpf)
  · have hhosteq : rep (next (next (mark e).root)) = f := by
      simpa only [host,haa,hab,Bool.false_eq_true,if_false,if_true] using heq
    have hr : (mark f).root = next (next (mark e).root) := hhosteq ▸ (hrep _).2.1
    exact no_conflict_opposite_five haa hr hconf
  · have hhosteq : e = rep (next (next (mark f).root)) := by
      simpa only [host,haa,hab,Bool.false_eq_true,if_false,if_true] using heq
    have hr : (mark e).root = next (next (mark f).root) := hhosteq.symm ▸ (hrep _).2.1
    exact no_conflict_opposite_five hab hr (conflict_symm hconf)
  · exact hne (by simpa only [host,haa,hab,if_true] using heq)

theorem colorable_degreeThree (mark : A → Mark n) (l : List A)
    (hn : 3 ≤ n) (hl : l.Nodup) (hArc : ∀ i, 0 < multiplicity mark l i)
    (hd : ∀ i, degree mark l i ≤ 3) :
    Colorable (fun e f => Conflict (mark e) (mark f)) l 7 := by
  by_cases h : n = 5
  · subst n
    exact colorable_degreeThree_five mark l hArc hd
  · exact colorable_degreeThree_other mark l hn h hl hArc hd

end OuterplanarStrong.CycleModel
