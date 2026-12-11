import OuterplanarStrong.CycleMatching

namespace OuterplanarStrong.CycleModel

open CycleIndex

universe u
variable {A : Type u} {n : Nat}

/-- In the presence of a unit-multiplicity arc, alternate along the heavy runs.
Then fill in the remaining vertices of maximum degree with pendant labels. -/
theorem exists_heavy_matching (mark : A → Mark n) (l : List A) {D : Nat}
    (hn : 3 ≤ n) (hl : l.Nodup) (hD : 3 ≤ D)
    (hArc : ∀ i, 0 < multiplicity mark l i) (hd : ∀ i, degree mark l i ≤ D)
    (hUnit : ∃ i, multiplicity mark l i = 1)
    (hPendants : ∀ e ∈ l, (mark e).arc = false →
      multiplicity mark l (prev (mark e).root) = 1 ∧ multiplicity mark l (mark e).root = 1) :
    ∃ P : A → Prop,
      (∀ i, degree mark (select l P) i ≤ 1) ∧
      (∀ i, 0 < multiplicity mark (select l (fun e => ¬ P e)) i) ∧
      (∀ i, degree mark (select l (fun e => ¬ P e)) i ≤ D - 1) := by
  classical
  obtain ⟨anchor,hanchor⟩ := hUnit
  obtain ⟨rep,hrep⟩ := exists_arc_representatives mark l hArc
  let m := multiplicity mark l
  let heavy (i : Fin n) := decide (2 ≤ m i)
  let q := chosen anchor heavy
  have ha : heavy anchor = false := by
    change m anchor = 1 at hanchor
    simp [heavy,hanchor]
  have qHeavy (i : Fin n) (hq : q i = true) : 2 ≤ m i :=
    of_decide_eq_true (heavy_of_chosen ha hq)
  have qNoPrev (i : Fin n) (hq : q i = true) : q (prev i) = false :=
    prev_not_chosen_of_chosen ha hq
  have qEither (i : Fin n) (hi : 2 ≤ m i) : q i = true ∨ q (prev i) = true :=
    chosen_or_prev_of_heavy ha (decide_eq_true hi)
  let High (i : Fin n) := m (prev i) = 1 ∧ m i = 1 ∧ degree mark l i = D
  have hpend (i : Fin n) (hi : High i) : ∃ e ∈ l, Pendant mark i e := by
    obtain ⟨hprev,hhere,hdeg⟩ := hi
    have he := degree_eq mark (by omega) l i
    change degree mark l i = m (prev i) + m i + pendantCount mark l i at he
    apply (tally_pos (P := Pendant mark i)).mp
    change 0 < pendantCount mark l i
    omega
  let pen (i : Fin n) := if hi : High i then Classical.choose (hpend i hi) else rep i
  have hpen (i : Fin n) (hi : High i) : pen i ∈ l ∧ Pendant mark i (pen i) := by
    simpa only [pen,dif_pos hi] using Classical.choose_spec (hpend i hi)
  let P (e : A) :=
    (∃ i, q i = true ∧ e = rep i) ∨ (∃ i, High i ∧ e = pen i)
  let C (i : Fin n) (e : A) :=
    (q (prev i) = true ∧ e = rep (prev i)) ∨
      (q i = true ∧ e = rep i) ∨ (High i ∧ e = pen i)
  have hclass (i : Fin n) (e : A) (hp : P e) (hm : (mark e).Has i) : C i e := by
    rcases hp with ⟨j,hq,rfl⟩ | ⟨j,ht,rfl⟩
    · have hr := (hrep j).2.1
      rcases hm with he | ⟨_,he⟩
      · have hh : i = j := he.trans hr
        subst j
        exact Or.inr (Or.inl ⟨hq,rfl⟩)
      · have hh : prev i = j := by rw [he,prev_next,hr]
        subst j
        exact Or.inl ⟨hq,rfl⟩
    · have hr := (hpen j ht).2.1
      have ha := (hpen j ht).2.2
      rcases hm with he | ⟨he,_⟩
      · have hh : i = j := he.trans hr
        subst j
        exact Or.inr (Or.inr ⟨ht,rfl⟩)
      · rw [ha] at he
        contradiction
  have hmatch (i : Fin n) : degree mark (select l P) i ≤ 1 := by
    apply tally_at_most_one (select_nodup hl P)
    intro e he hm f hf hn'
    have hec := hclass i e (mem_select.mp he).2 hm
    have hfc := hclass i f (mem_select.mp hf).2 hn'
    unfold C at hec hfc
    by_cases hnow : q i = true
    · have hbefore : q (prev i) ≠ true := by simp [qNoPrev i hnow]
      have hhigh : ¬ High i := by
        intro hhi
        have hbig := qHeavy i hnow
        exact (by omega : m i ≠ 1) hhi.2.1
      simp only [hnow,hbefore,hhigh,Bool.false_eq_true,false_and,or_false,false_or,true_and] at hec hfc
      exact hec.trans hfc.symm
    · by_cases hbefore : q (prev i) = true
      · have hhigh : ¬ High i := by
          intro hhi
          have hbig := qHeavy (prev i) hbefore
          exact (by omega : m (prev i) ≠ 1) hhi.1
        simp only [hnow,hbefore,hhigh,Bool.false_eq_true,false_and,or_false,true_and] at hec hfc
        exact hec.trans hfc.symm
      · simp only [hnow,hbefore,Bool.false_eq_true,false_and,false_or] at hec hfc
        exact hec.2.trans hfc.2.symm
  have hArcRoot (i : Fin n) : (mark (rep i)).Has i :=
    has_of_inArc_root mark (hrep i).2
  have hArcPrev (i : Fin n) : (mark (rep (prev i))).Has i := by
    simpa only [next_prev] using (has_of_inArc_next mark (hrep (prev i)).2)
  have hpzero (i : Fin n) (hi : 2 ≤ m (prev i) ∨ 2 ≤ m i) :
      pendantCount mark l i = 0 := by
    by_cases hp : 0 < pendantCount mark l i
    · obtain ⟨e,he,hep⟩ := tally_pos.mp hp
      have hz := hPendants e he hep.2
      rw [hep.1] at hz
      change m (prev i) = 1 ∧ m i = 1 at hz
      omega
    · omega
  have hcover (i : Fin n) (hDi : degree mark l i = D) :
      ∃ e ∈ select l P, (mark e).Has i := by
    have hleft (h : q (prev i) = true) : ∃ e ∈ select l P, (mark e).Has i :=
      ⟨rep (prev i),mem_select.mpr ⟨(hrep _).1,Or.inl ⟨prev i,h,rfl⟩⟩,hArcPrev i⟩
    have hright (h : q i = true) : ∃ e ∈ select l P, (mark e).Has i :=
      ⟨rep i,mem_select.mpr ⟨(hrep _).1,Or.inl ⟨i,h,rfl⟩⟩,hArcRoot i⟩
    by_cases hi : 2 ≤ m i
    · exact (qEither i hi).elim hright hleft
    · have hpos := hArc i
      change 0 < m i at hpos
      have hmi : m i = 1 := by omega
      by_cases hj : 2 ≤ m (prev i)
      · obtain hq | hq := qEither (prev i) hj
        · exact hleft hq
        · have hheavy := qHeavy (prev (prev i)) hq
          have hp0 := hpzero i (Or.inl hj)
          have hprev := hd (prev i)
          rw [degree_eq mark (by omega)] at hprev
          have htotal := degree_eq mark (by omega) l i
          change m (prev (prev i)) + m (prev i) + pendantCount mark l (prev i) ≤ D at hprev
          change degree mark l i = m (prev i) + m i + pendantCount mark l i at htotal
          omega
      · have hpos' := hArc (prev i)
        change 0 < m (prev i) at hpos'
        have hhi : High i := ⟨by omega,hmi,hDi⟩
        have hp := hpen i hhi
        exact ⟨pen i,mem_select.mpr ⟨hp.1,Or.inr ⟨i,hhi,rfl⟩⟩,Or.inl hp.2.1.symm⟩
  refine ⟨P,hmatch,?_,?_⟩
  · intro i
    have hlim : multiplicity mark (select l P) i ≤ 1 :=
      Nat.le_trans (tally_mono _ (fun _ _ => has_of_inArc_root mark)) (hmatch i)
    have hsplit := tally_split l (InArc mark i) P
    change m i = multiplicity mark (select l P) i +
      multiplicity mark (select l (fun e => ¬P e)) i at hsplit
    by_cases hm : 2 ≤ m i
    · omega
    · have hmzero : multiplicity mark (select l P) i = 0 := by
        by_cases hpos : 0 < multiplicity mark (select l P) i
        · obtain ⟨e,he,hE⟩ := tally_pos.mp hpos
          rcases (mem_select.mp he).2 with ⟨j,hq,rfl⟩ | ⟨j,hhi,rfl⟩
          · have hj : j = i := (hrep j).2.1.symm.trans hE.1
            exact (hm (hj ▸ qHeavy j hq)).elim
          · have hfalse := (hpen j hhi).2.2
            have ht := hE.2
            rw [hfalse] at ht
            contradiction
        · omega
      have hh := hArc i
      change 0 < m i at hh
      omega
  · intro i
    have hsplit := tally_split l (fun e => (mark e).Has i) P
    change degree mark l i = degree mark (select l P) i +
      degree mark (select l (fun e => ¬P e)) i at hsplit
    have hle := hd i
    by_cases he : degree mark l i = D
    · have hpos : 0 < degree mark (select l P) i := tally_pos.mpr (hcover i he)
      omega
    · omega

end OuterplanarStrong.CycleModel
