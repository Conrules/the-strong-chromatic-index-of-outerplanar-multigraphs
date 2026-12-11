import OuterplanarStrong.CycleIndices
import OuterplanarStrong.RelationColoring

namespace OuterplanarStrong

namespace CycleModel

open CycleIndex RelationColoring

universe u

variable {A : Type u}

noncomputable def select (l : List A) (P : A → Prop) : List A := by
  classical
  exact l.filter (fun a => decide (P a))

noncomputable def tally (l : List A) (P : A → Prop) : Nat :=
  (select l P).length

@[simp] theorem mem_select {l : List A} {P : A → Prop} {a : A} :
    a ∈ select l P ↔ a ∈ l ∧ P a := by
  classical
  simp [select]

theorem select_sublist (l : List A) (P : A → Prop) : (select l P).Sublist l := by
  classical
  exact List.filter_sublist

theorem select_nodup {l : List A} (hn : l.Nodup) (P : A → Prop) :
    (select l P).Nodup :=
  hn.sublist (select_sublist l P)

theorem tally_pos {l : List A} {P : A → Prop} :
    0 < tally l P ↔ ∃ a ∈ l, P a := by
  rw [tally, List.length_pos_iff_exists_mem]
  simp only [mem_select]

theorem tally_mono (l : List A) {P Q : A → Prop}
    (h : ∀ a ∈ l, P a → Q a) : tally l P ≤ tally l Q := by
  classical
  simp only [tally, select, ← List.countP_eq_length_filter]
  apply List.countP_mono_left
  intro a ha hp
  simpa only [decide_eq_true_eq] using h a ha (of_decide_eq_true hp)

theorem tally_congr (l : List A) {P Q : A → Prop}
    (h : ∀ a ∈ l, P a ↔ Q a) : tally l P = tally l Q :=
  Nat.le_antisymm (tally_mono l (fun a ha => (h a ha).1))
    (tally_mono l (fun a ha => (h a ha).2))

theorem tally_or_le (l : List A) (P Q : A → Prop) :
    tally l (fun a => P a ∨ Q a) ≤ tally l P + tally l Q := by
  classical
  induction l with
  | nil => simp [tally, select]
  | cons a l ih =>
    by_cases hp : P a <;> by_cases hq : Q a <;>
      simp [tally, select, hp, hq] at ih ⊢ <;> omega

theorem tally_or_eq (l : List A) (P Q : A → Prop)
    (h : ∀ a ∈ l, P a → ¬Q a) :
    tally l (fun a => P a ∨ Q a) = tally l P + tally l Q := by
  classical
  induction l with
  | nil => simp [tally, select]
  | cons a l ih =>
    have ih' := ih (fun b hb => h b (List.mem_cons_of_mem a hb))
    by_cases hp : P a
    · have hq := h a (by simp) hp
      simp [tally, select, hp, hq] at ih' ⊢
      omega
    · by_cases hq : Q a <;> simp [tally, select, hp, hq] at ih' ⊢ <;> omega

theorem tally_select (l : List A) (P Q : A → Prop) :
    tally (select l P) Q = tally l (fun a => P a ∧ Q a) := by
  classical
  induction l with
  | nil => simp [tally, select]
  | cons a l ih =>
    by_cases hp : P a <;> by_cases hq : Q a <;> simp [tally, select, hp, hq] at ih ⊢ <;> omega

theorem tally_split (l : List A) (P Q : A → Prop) :
    tally l P = tally (select l Q) P + tally (select l (fun a => ¬Q a)) P := by
  rw [tally_select, tally_select, ← tally_or_eq]
  · apply tally_congr
    intro a ha
    by_cases h : Q a <;> simp [h]
  · intro a ha hp hq
    exact hq.1 hp.1

theorem tally_at_most_one {l : List A} (hn : l.Nodup) {P : A → Prop}
    (h : ∀ a ∈ l, P a → ∀ b ∈ l, P b → a = b) :
    tally l P ≤ 1 := by
  by_cases hp : 0 < tally l P
  · obtain ⟨a, ha, hpa⟩ := tally_pos.mp hp
    have hsub : select l P ⊆ [a] := by
      intro b hb
      obtain ⟨hbl, hbP⟩ := mem_select.mp hb
      exact List.mem_singleton.mpr (h b hbl hbP a ha hpa)
    exact (select_nodup hn P).length_le_of_subset hsub
  · omega

theorem tally_one_of_unique {l : List A} (hn : l.Nodup) {a : A} (ha : a ∈ l) :
    tally l (fun b => b = a) = 1 := by
  have hp : 0 < tally l (fun b => b = a) := tally_pos.mpr ⟨a, ha, rfl⟩
  have hle := tally_at_most_one hn (P := fun b => b = a)
    (fun b _ hb c _ hc => hb.trans hc.symm)
  omega

theorem colorable_of_partition {R : A → A → Prop} (l : List A) (P : A → Prop)
    {k₁ k₂ : Nat} (h₁ : Colorable R (select l P) k₁)
    (h₂ : Colorable R (select l (fun x => ¬ P x)) k₂) :
    Colorable R l (k₁ + k₂) := by
  have hdis : ∀ a ∈ select l P, a ∉ select l (fun x => ¬ P x) := by
    intro a ha hb
    exact (mem_select.mp hb).2 (mem_select.mp ha).2
  apply (colorable_add_disjoint_palettes h₁ h₂ hdis).subset
  intro a ha
  by_cases h : P a <;> simp [ha, h]

theorem extend_coloring {R : A → A → Prop}
    (hsym : ∀ ⦃a b⦄, R a b → R b a) (l : List A) (P : A → Prop) (k : Nat)
    (hn : l.Nodup) (hcolor : Colorable R (select l P) k)
    (hdeg : ∀ a ∈ l, ¬P a → (neighbors R a l).length < k) :
    Colorable R l k := by
  have haux : ∀ (missing : List A), missing.Nodup →
      (∀ a ∈ missing, a ∈ l ∧ ¬P a) →
      Colorable R (missing ++ select l P) k := by
    intro missing
    induction missing with
    | nil => simpa using hcolor
    | cons b tl iht =>
      intro hbnd hbsub
      obtain ⟨hbnot, htnd⟩ := List.nodup_cons.mp hbnd
      have ht := iht htnd (fun d hd => hbsub d (List.mem_cons_of_mem b hd))
      simp only [List.cons_append]
      apply ht.cons hsym
      · simp only [List.mem_append, mem_select, not_or]
        exact ⟨hbnot, fun h => (hbsub b (by simp)).2 h.2⟩
      · have hs : neighbors R b (tl ++ select l P) ⊆ neighbors R b l := by
          intro d hd
          rw [mem_neighbors] at hd ⊢
          refine ⟨?_, hd.2⟩
          rcases List.mem_append.mp hd.1 with hl | hl
          · exact (hbsub d (by simp [hl])).1
          · exact (mem_select.mp hl).1
        have hnd : (tl ++ select l P).Nodup := by
          apply List.nodup_append.mpr
          refine ⟨htnd, select_nodup hn P, ?_⟩
          intro d hd1 f hd2 hdf
          subst f
          exact (hbsub d (by simp [hd1])).2 (mem_select.mp hd2).2
        have hnn : (neighbors R b (tl ++ select l P)).Nodup := by
          unfold neighbors
          exact hnd.sublist List.filter_sublist
        exact Nat.lt_of_le_of_lt (hnn.length_le_of_subset hs)
          (hdeg b (hbsub b (by simp)).1 (hbsub b (by simp)).2)
  have hf := haux (select l (fun a => ¬P a)) (select_nodup hn _)
    (fun _ hb => mem_select.mp hb)
  apply hf.subset
  intro b hb
  by_cases h : P b <;> simp [hb, h]

/-- The core vertices marked by an edge label form a vertex or a consecutive pair. -/
structure Mark (n : Nat) where
  root : Fin n
  arc : Bool

def Mark.Has {n : Nat} (b : Mark n) (i : Fin n) : Prop :=
  i = b.root ∨ (b.arc = true ∧ i = next b.root)

def Near {n : Nat} (i j : Fin n) : Prop :=
  j = i ∨ j = prev i ∨ j = next i

theorem Near.symm {n : Nat} {i j : Fin n} (h : Near i j) : Near j i := by
  rcases h with rfl | rfl | rfl
  · exact Or.inl rfl
  · exact Or.inr (Or.inr (by simp))
  · exact Or.inr (Or.inl (by simp))

def Conflict {n : Nat} (e f : Mark n) : Prop :=
  ∃ i j, e.Has i ∧ f.Has j ∧ Near i j

theorem conflict_symm {n : Nat} {e f : Mark n} (h : Conflict e f) : Conflict f e := by
  obtain ⟨i, j, hi, hj, hnear⟩ := h
  exact ⟨j, i, hj, hi, hnear.symm⟩

variable {n : Nat} (mark : A → Mark n)

def InArc (i : Fin n) (e : A) : Prop :=
  (mark e).root = i ∧ (mark e).arc = true

def Pendant (i : Fin n) (e : A) : Prop :=
  (mark e).root = i ∧ (mark e).arc = false

noncomputable def multiplicity (l : List A) (i : Fin n) : Nat :=
  tally l (InArc mark i)

noncomputable def pendantCount (l : List A) (i : Fin n) : Nat :=
  tally l (Pendant mark i)

noncomputable def degree (l : List A) (i : Fin n) : Nat :=
  tally l (fun e => (mark e).Has i)

theorem mark_iff (e : A) (i : Fin n) :
    (mark e).Has i ↔ InArc mark (prev i) e ∨ InArc mark i e ∨ Pendant mark i e := by
  unfold Mark.Has InArc Pendant
  cases (mark e).arc <;> simp only [Bool.false_eq_true, Bool.true_eq_false, true_and,
    false_and, and_true, and_false, false_or, or_false] <;>
    constructor <;> intro h' <;> first
      | exact h'.symm
      | rcases h' with hr | hr
        · exact Or.inr hr.symm
        · exact Or.inl (by rw [hr, prev_next])
      | rcases h' with hr | hr
        · exact Or.inr (by rw [hr, next_prev])
        · exact Or.inl hr.symm

theorem degree_eq (hn : 2 ≤ n) (l : List A) (i : Fin n) :
    degree mark l i =
      multiplicity mark l (prev i) + multiplicity mark l i + pendantCount mark l i := by
  have hne : prev i ≠ i := by
    intro h
    exact next_ne_self hn i (by simpa only [next_prev] using congrArg next h.symm)
  unfold degree multiplicity pendantCount
  rw [tally_congr l (fun e _ => mark_iff mark e i)]
  rw [tally_or_eq, tally_or_eq]
  · omega
  · intro e _ h₁ h₂
    simp [Pendant, h₁.2] at h₂
  · intro e _ h₁ h₂
    rcases h₂ with h₂ | h₂
    · exact hne (h₁.1.symm.trans h₂.1)
    · simp [Pendant, h₁.2] at h₂

end CycleModel

end OuterplanarStrong
