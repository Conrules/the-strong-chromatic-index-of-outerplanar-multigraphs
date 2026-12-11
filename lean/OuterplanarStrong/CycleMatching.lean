import OuterplanarStrong.CycleModel

namespace OuterplanarStrong.CycleModel

open CycleIndex RelationColoring

universe u
variable {A : Type u} {n : Nat}

theorem eq_of_tally_le_one {l : List A} {P : A → Prop} (h : tally l P ≤ 1)
    {a b : A} (ha : a ∈ l) (hpa : P a) (hb : b ∈ l) (hpb : P b) : a = b := by
  classical
  by_cases hne : a = b
  · exact hne
  exfalso
  have hnd : ([a,b] : List A).Nodup := by simp [hne]
  have hsub : ([a,b] : List A) ⊆ select l P := by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact mem_select.mpr ⟨ha,hpa⟩
    · exact mem_select.mpr ⟨hb,hpb⟩
  have hl := hnd.length_le_of_subset hsub
  change 2 ≤ tally l P at hl
  omega

theorem tally_le_length (l : List A) (P : A → Prop) : tally l P ≤ l.length :=
  (select_sublist l P).length_le

theorem tally_eq_length (l : List A) {P : A → Prop} (h : ∀ a ∈ l, P a) :
    tally l P = l.length := by
  classical
  rw [tally, select, List.length_filter_eq_length_iff]
  intro a ha
  exact decide_eq_true (h a ha)

theorem tally_nested (l : List A) (P Q : A → Prop) : tally (select l P) Q ≤ tally l Q := by
  rw [tally_select]
  exact tally_mono l (fun _ _ h => h.2)

theorem tally_cover (l : List A) (Ps : List (A → Prop)) {P : A → Prop}
    (h : ∀ a ∈ l, P a → ∃ Q ∈ Ps, Q a) :
    tally l P ≤ (Ps.map (tally l)).sum := by
  apply Nat.le_trans (tally_mono l h)
  clear h P
  induction Ps with
  | nil =>
    classical
    simp [tally, select]
  | cons Q Qs ih =>
    have he : tally l (fun a => ∃ R ∈ Q :: Qs, R a) =
        tally l (fun a => Q a ∨ ∃ R ∈ Qs, R a) := by
      apply tally_congr
      intro a _
      constructor
      · rintro ⟨R,hR,hRa⟩
        rcases List.mem_cons.mp hR with rfl | hR
        · exact Or.inl hRa
        · exact Or.inr ⟨R,hR,hRa⟩
      · rintro (hQ | ⟨R,hR,hRa⟩)
        · exact ⟨Q, by simp, hQ⟩
        · exact ⟨R, List.mem_cons_of_mem Q hR, hRa⟩
    rw [he, List.map_cons, List.sum_cons]
    have h := tally_or_le l Q (fun a => ∃ R ∈ Qs, R a)
    omega

theorem has_of_inArc_root (mark : A → Mark n) {i : Fin n} {e : A}
    (h : InArc mark i e) : (mark e).Has i :=
  Or.inl h.1.symm

theorem has_of_inArc_next (mark : A → Mark n) {i : Fin n} {e : A}
    (h : InArc mark i e) : (mark e).Has (next i) :=
  Or.inr ⟨h.2,congrArg next h.1.symm⟩

theorem exists_arc_representatives (mark : A → Mark n) (l : List A)
    (hArc : ∀ i, 0 < multiplicity mark l i) :
    ∃ rep : Fin n → A, ∀ i, rep i ∈ l ∧ InArc mark i (rep i) := by
  classical
  have he (i) : ∃ e ∈ l, InArc mark i e := tally_pos.mp (hArc i)
  exact ⟨fun i => Classical.choose (he i), fun i => Classical.choose_spec (he i)⟩

theorem reps_injective (mark : A → Mark n) {rep : Fin n → A}
    (h : ∀ i, InArc mark i (rep i)) : Function.Injective rep := by
  intro i j he
  exact (h i).1.symm.trans ((congrArg (fun e => (mark e).root) he).trans (h j).1)

theorem conflict_reflexive (m : Mark n) : Conflict m m :=
  ⟨m.root,m.root,Or.inl rfl,Or.inl rfl,Or.inl rfl⟩

theorem neighbors_eq_select (R : A → A → Prop) (e : A) (l : List A) :
    neighbors R e l = select l (fun f => e ≠ f ∧ R e f) := by
  classical
  simp only [neighbors, select]
  apply List.filter_congr
  intro f _
  by_cases h : e ≠ f ∧ R e f <;> simp [h]

theorem neighbors_length_add_one (mark : A → Mark n) (l : List A) (hl : l.Nodup)
    {e : A} (he : e ∈ l) :
    (neighbors (fun a b => Conflict (mark a) (mark b)) e l).length + 1 =
      tally l (fun f => Conflict (mark e) (mark f)) := by
  classical
  have hcongr : tally l (fun f => Conflict (mark e) (mark f)) =
      tally l (fun f => (e ≠ f ∧ Conflict (mark e) (mark f)) ∨ f = e) := by
    apply tally_congr
    intro f _
    constructor
    · intro hc
      by_cases h : f = e
      · exact Or.inr h
      · exact Or.inl ⟨Ne.symm h,hc⟩
    · rintro (h | rfl)
      · exact h.2
      · exact conflict_reflexive _
  rw [hcongr, tally_or_eq, tally_one_of_unique hl he]
  · rw [neighbors_eq_select, tally]
  · intro a _ hn heq
    exact hn.1 heq.symm

theorem root_eq_or_prev_of_has {m : Mark n} {i : Fin n} (h : m.Has i) :
    m.root = i ∨ m.root = prev i := by
  rcases h with h | ⟨_,h⟩
  · exact Or.inl h.symm
  · exact Or.inr (by rw [h,prev_next])

theorem root_span_of_conflict {a b : Mark n} (h : Conflict a b) :
    b.root = prev (prev a.root) ∨ b.root = prev a.root ∨ b.root = a.root ∨
      b.root = next a.root ∨ b.root = next (next a.root) := by
  obtain ⟨i,j,hi,hj,hij⟩ := h
  obtain hroot | hroot := root_eq_or_prev_of_has hj
  all_goals
    rcases hi with rfl | ⟨_,rfl⟩
    all_goals
      rcases hij with rfl | rfl | rfl
      all_goals simp [hroot]

def rightExterior (m : Mark n) : Fin n :=
  if m.arc then next (next m.root) else next m.root

theorem near_mark_boundary {m : Mark n} {i j : Fin n} (hi : m.Has i) (hij : Near i j) :
    m.Has j ∨ j = prev m.root ∨ j = rightExterior m := by
  rcases hi with rfl | ⟨ha,rfl⟩
  · rcases hij with rfl | rfl | rfl
    · exact Or.inl (Or.inl rfl)
    · exact Or.inr (Or.inl rfl)
    · cases ha : m.arc
      · exact Or.inr (Or.inr (by simp [rightExterior,ha]))
      · exact Or.inl (Or.inr ⟨ha,rfl⟩)
  · rcases hij with rfl | rfl | rfl
    · exact Or.inl (Or.inr ⟨ha,rfl⟩)
    · exact Or.inl (Or.inl (prev_next _))
    · exact Or.inr (Or.inr (by simp [rightExterior,ha]))

theorem matching_colorable (mark : A → Mark n) (l : List A) (hl : l.Nodup)
    (hmatch : ∀ i, degree mark l i ≤ 1) :
    Colorable (fun e f => Conflict (mark e) (mark f)) l 3 := by
  apply colorable_of_neighbor_bound _ (fun {_ _} h => conflict_symm h) l 3 hl
  intro e he
  let i := prev (mark e).root
  let j := rightExterior (mark e)
  have hs : (neighbors (fun a b => Conflict (mark a) (mark b)) e l).length ≤
      tally l (fun f => (mark f).Has i ∨ (mark f).Has j) := by
    rw [neighbors_eq_select]
    change tally l _ ≤ _
    apply tally_mono
    intro f hf h
    obtain ⟨x,y,hx,hy,hxy⟩ := h.2
    rcases near_mark_boundary hx hxy with hn | hleft | hright
    · exact (h.1 (eq_of_tally_le_one (hmatch y) he hn hf hy)).elim
    · left
      change (mark f).Has (prev (mark e).root)
      exact hleft ▸ hy
    · right
      change (mark f).Has (rightExterior (mark e))
      exact hright ▸ hy
  have hlim := tally_or_le l (fun f => (mark f).Has i) (fun f => (mark f).Has j)
  have hli := hmatch i
  have hlj := hmatch j
  unfold degree at hli hlj
  omega

end OuterplanarStrong.CycleModel
