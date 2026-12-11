import Lean

namespace OuterplanarStrong

namespace RelationColoring

universe u

variable {A : Type u}

/-- A coloring of an active list. Colors outside the list are immaterial. -/
def Colorable (R : A → A → Prop) (active : List A) (k : Nat) : Prop :=
  ∃ c : A → Nat,
    (∀ a ∈ active, c a < k) ∧
    (∀ a ∈ active, ∀ b ∈ active, a ≠ b → R a b → c a ≠ c b)

theorem Colorable.mono_palette {R : A → A → Prop} {active : List A} {k l : Nat}
    (h : Colorable R active k) (hkl : k ≤ l) : Colorable R active l := by
  obtain ⟨c, hc, hp⟩ := h
  exact ⟨c, fun a ha => Nat.lt_of_lt_of_le (hc a ha) hkl, hp⟩

theorem Colorable.subset {R : A → A → Prop} {active smaller : List A} {k : Nat}
    (h : Colorable R active k) (hs : ∀ a ∈ smaller, a ∈ active) :
    Colorable R smaller k := by
  obtain ⟨c, hc, hp⟩ := h
  exact ⟨c, fun a ha => hc a (hs a ha), fun a ha b hb => hp a (hs a ha) b (hs b hb)⟩

theorem Colorable.of_weaker {R S : A → A → Prop} {active : List A} {k : Nat}
    (h : Colorable S active k)
    (hs : ∀ a ∈ active, ∀ b ∈ active, a ≠ b → R a b → S a b) :
    Colorable R active k := by
  obtain ⟨c, hc, hp⟩ := h
  exact ⟨c, hc, fun a ha b hb hab hR => hp a ha b hb hab (hs a ha b hb hab hR)⟩

theorem exists_color_outside (l : List Nat) (k : Nat) (h : l.length < k) :
    ∃ c, c < k ∧ c ∉ l := by
  induction k generalizing l with
  | zero => omega
  | succ k ih =>
    by_cases hm : k ∈ l
    · have hlength : (l.erase k).length + 1 = l.length := by
        have hlen := List.length_erase_of_mem hm
        have hpos : l.length > 0 := by
          cases l <;> simp_all
        omega
      obtain ⟨c, hc, hno⟩ := ih (l.erase k) (by omega)
      refine ⟨c, by omega, ?_⟩
      intro hmem
      apply hno
      exact List.mem_erase_of_ne (by omega) |>.2 hmem
    · exact ⟨k, by omega, hm⟩

noncomputable def neighbors (R : A → A → Prop) (a : A) (l : List A) : List A := by
  classical
  exact l.filter fun b => decide (a ≠ b ∧ R a b)

@[simp] theorem mem_neighbors (R : A → A → Prop) (a b : A) (l : List A) :
    b ∈ neighbors R a l ↔ b ∈ l ∧ a ≠ b ∧ R a b := by
  classical
  simp [neighbors]

theorem neighbors_cons_length_le (R : A → A → Prop) (a b : A) (l : List A) :
    (neighbors R a l).length ≤ (neighbors R a (b :: l)).length := by
  classical
  simp only [neighbors, List.filter_cons]
  split <;> simp

theorem neighbors_self_cons (R : A → A → Prop) (a : A) (l : List A) :
    neighbors R a (a :: l) = neighbors R a l := by
  classical
  simp [neighbors]

theorem Colorable.cons {R : A → A → Prop} (hsym : ∀ ⦃a b⦄, R a b → R b a)
    {l : List A} {k : Nat} (hcolor : Colorable R l k) {a : A} (ha : a ∉ l)
    (hdeg : (neighbors R a l).length < k) : Colorable R (a :: l) k := by
  classical
  obtain ⟨f, hf, hproper⟩ := hcolor
  obtain ⟨c, hc, hout⟩ := exists_color_outside ((neighbors R a l).map f) k (by
    simpa only [List.length_map] using hdeg)
  refine ⟨fun b => if b = a then c else f b, ?_, ?_⟩
  · intro b hb
    simp only [List.mem_cons] at hb
    rcases hb with rfl | hb
    · simpa using hc
    · have hba : b ≠ a := fun h => h ▸ hb |> ha
      simpa only [if_neg hba] using hf b hb
  · intro b hb d hd hbd hR
    simp only [List.mem_cons] at hb hd
    rcases hb with rfl | hb <;> rcases hd with rfl | hd
    · exact (hbd rfl).elim
    · have hne : d ≠ b := Ne.symm hbd
      simp only [if_neg hne]
      intro h
      exact hout (List.mem_map.mpr ⟨d, (mem_neighbors _ _ _ _).mpr ⟨hd, hbd, hR⟩, h.symm⟩)
    · simp only [if_neg hbd]
      intro h
      exact hout (List.mem_map.mpr ⟨b, (mem_neighbors _ _ _ _).mpr ⟨hb, hbd.symm, hsym hR⟩, h⟩)
    · have hbne : b ≠ a := fun h => h ▸ hb |> ha
      have hdne : d ≠ a := fun h => h ▸ hd |> ha
      simpa only [if_neg hbne, if_neg hdne] using hproper b hb d hd hbd hR

theorem colorable_of_neighbor_bound (R : A → A → Prop)
    (hsym : ∀ ⦃a b⦄, R a b → R b a) (l : List A) (k : Nat)
    (hn : l.Nodup) (hd : ∀ a ∈ l, (neighbors R a l).length < k) :
    Colorable R l k := by
  induction l with
  | nil => exact ⟨fun _ => 0, by simp, by simp⟩
  | cons a l ih =>
    obtain ⟨hna, hnl⟩ := List.nodup_cons.mp hn
    have htail : ∀ b ∈ l, (neighbors R b l).length < k := by
      intro b hb
      exact Nat.lt_of_le_of_lt (neighbors_cons_length_le R b a l) (hd b (by simp [hb]))
    apply (ih hnl htail).cons hsym hna
    simpa only [neighbors_self_cons] using hd a (by simp)

theorem colorable_add_disjoint_palettes {R : A → A → Prop} {l₁ l₂ : List A} {k₁ k₂ : Nat}
    (h₁ : Colorable R l₁ k₁) (h₂ : Colorable R l₂ k₂)
    (hd : ∀ a ∈ l₁, a ∉ l₂) : Colorable R (l₁ ++ l₂) (k₁ + k₂) := by
  classical
  obtain ⟨c₁, hc₁, hp₁⟩ := h₁
  obtain ⟨c₂, hc₂, hp₂⟩ := h₂
  refine ⟨fun a => if a ∈ l₁ then c₁ a else k₁ + c₂ a, ?_, ?_⟩
  · intro a ha
    rcases List.mem_append.mp ha with ha | ha
    · have hc := hc₁ a ha
      simp only [if_pos ha]
      omega
    · have hc := hc₂ a ha
      have hnot : a ∉ l₁ := fun h => hd a h ha
      simp only [if_neg hnot]
      omega
  · intro a ha b hb hab hR
    rcases List.mem_append.mp ha with ha | ha <;> rcases List.mem_append.mp hb with hb | hb
    · simpa only [if_pos ha, if_pos hb] using hp₁ a ha b hb hab hR
    · have hbnot : b ∉ l₁ := fun h => hd b h hb
      have hc := hc₁ a ha
      simp only [if_pos ha, if_neg hbnot]
      omega
    · have hanot : a ∉ l₁ := fun h => hd a h ha
      have hc := hc₁ b hb
      simp only [if_neg hanot, if_pos hb]
      omega
    · have hanot : a ∉ l₁ := fun h => hd a h ha
      have hbnot : b ∉ l₁ := fun h => hd b h hb
      have hc := hp₂ a ha b hb hab hR
      simp only [if_neg hanot, if_neg hbnot]
      omega

end RelationColoring

end OuterplanarStrong
