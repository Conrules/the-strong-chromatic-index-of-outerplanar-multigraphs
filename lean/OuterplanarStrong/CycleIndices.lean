import Lean

namespace OuterplanarStrong

namespace CycleIndex

def next {n : Nat} (i : Fin n) : Fin n :=
  ⟨(i.val + 1) % n, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩

def prev {n : Nat} (i : Fin n) : Fin n :=
  ⟨if i.val = 0 then n - 1 else i.val - 1, by
    have := i.isLt
    split <;> omega⟩

theorem val_next {n : Nat} (i : Fin n) :
    (next i).val = if i.val + 1 < n then i.val + 1 else 0 := by
  have := i.isLt
  unfold next
  simp only
  split
  · exact Nat.mod_eq_of_lt ‹_›
  · have h : i.val + 1 = n := by omega
    rw [h, Nat.mod_self]

@[simp] theorem prev_next {n : Nat} (i : Fin n) : prev (next i) = i := by
  have := i.isLt
  apply Fin.eq_of_val_eq
  change (if (next i).val = 0 then n - 1 else (next i).val - 1) = i.val
  rw [val_next]
  split <;> split <;> omega

@[simp] theorem next_prev {n : Nat} (i : Fin n) : next (prev i) = i := by
  have := i.isLt
  apply Fin.eq_of_val_eq
  rw [val_next]
  change (if (if i.val = 0 then n - 1 else i.val - 1) + 1 < n then
    (if i.val = 0 then n - 1 else i.val - 1) + 1 else 0) = i.val
  by_cases h : i.val = 0 <;> simp only [h, if_true, if_false] <;> split <;> omega

theorem next_injective {n : Nat} : Function.Injective (@next n) := by
  intro i j h
  have := congrArg prev h
  simpa only [prev_next] using this

theorem prev_injective {n : Nat} : Function.Injective (@prev n) := by
  intro i j h
  have := congrArg next h
  simpa only [next_prev] using this

theorem next_ne_self {n : Nat} (h : 2 ≤ n) (i : Fin n) : next i ≠ i := by
  intro he
  have he' := congrArg Fin.val he
  rw [val_next] at he'
  split at he' <;> omega

theorem next_next_ne_self {n : Nat} (h : 3 ≤ n) (i : Fin n) : next (next i) ≠ i := by
  intro he
  have he' := congrArg Fin.val he
  rw [val_next, val_next] at he'
  split at he' <;> split at he' <;> omega

theorem val_next_next {n : Nat} (i : Fin n) :
    (next (next i)).val = (i.val + 2) % n := by
  change ((i.val + 1) % n + 1) % n = (i.val + 2) % n
  rw [Nat.mod_add_mod]

/-- Put the blocks of length four before the blocks of length three. -/
def fourColor (n i : Nat) : Nat :=
  if i < 4 * (n % 3) then i % 4 else (i - 4 * (n % 3)) % 3

theorem fourColor_lt (n i : Nat) : fourColor n i < 4 := by
  unfold fourColor
  split <;> omega

theorem fourColor_ne_forward (n i d : Nat) (hn : 3 ≤ n) (hn5 : n ≠ 5)
    (hi : i < n) (hd : d = 1 ∨ d = 2) :
    fourColor n i ≠ fourColor n ((i + d) % n) := by
  have hwrap : (i + d) % n = (if i + d < n then i + d else i + d - n) := by
    split
    · exact Nat.mod_eq_of_lt ‹_›
    · rw [Nat.mod_eq_sub_mod (by omega)]
      exact Nat.mod_eq_of_lt (by omega)
  have hr : n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2 := by omega
  rcases hr with hr | hr | hr <;> simp only [fourColor, hwrap, hr, Nat.mul_zero,
    Nat.mul_one, Nat.reduceMul, Nat.not_lt_zero, Nat.sub_zero, if_false]
  all_goals repeat' split
  all_goals omega

def colorFour {n : Nat} (i : Fin n) : Fin 4 :=
  ⟨fourColor n i.val, fourColor_lt n i.val⟩

theorem colorFour_ne_next {n : Nat} (hn : 3 ≤ n) (hn5 : n ≠ 5) (i : Fin n) :
    colorFour i ≠ colorFour (next i) := by
  intro h
  exact fourColor_ne_forward n i.val 1 hn hn5 i.isLt (.inl rfl) (congrArg Fin.val h)

theorem colorFour_ne_next_next {n : Nat} (hn : 3 ≤ n) (hn5 : n ≠ 5) (i : Fin n) :
    colorFour i ≠ colorFour (next (next i)) := by
  intro h
  have h' := congrArg Fin.val h
  change fourColor n i.val = fourColor n (next (next i)).val at h'
  rw [val_next_next] at h'
  exact fourColor_ne_forward n i.val 2 hn hn5 i.isLt (.inr rfl) h'

/-- The distance in the forward direction from a fixed starting position. -/
def offset {n : Nat} (anchor i : Fin n) : Nat :=
  if anchor.val ≤ i.val then i.val - anchor.val else n - anchor.val + i.val

def advance {n : Nat} (anchor : Fin n) (k : Nat) : Fin n :=
  ⟨(anchor.val + k) % n, Nat.mod_lt _ (Nat.zero_lt_of_lt anchor.isLt)⟩

@[simp] theorem offset_self {n : Nat} (anchor : Fin n) : offset anchor anchor = 0 := by
  simp [offset]

theorem offset_eq_zero {n : Nat} (anchor i : Fin n) :
    offset anchor i = 0 ↔ i = anchor := by
  constructor
  · intro h
    apply Fin.eq_of_val_eq
    have := anchor.isLt
    unfold offset at h
    split at h <;> omega
  · rintro rfl
    exact offset_self _

@[simp] theorem advance_offset {n : Nat} (anchor i : Fin n) :
    advance anchor (offset anchor i) = i := by
  apply Fin.eq_of_val_eq
  change (anchor.val + offset anchor i) % n = i.val
  have ha := anchor.isLt
  have hi := i.isLt
  unfold offset
  split
  · have he : anchor.val + (i.val - anchor.val) = i.val := by omega
    rw [he, Nat.mod_eq_of_lt hi]
  · have he : anchor.val + (n - anchor.val + i.val) = n + i.val := by omega
    rw [he, Nat.add_mod, Nat.mod_self, Nat.zero_add, Nat.mod_mod, Nat.mod_eq_of_lt hi]

theorem offset_prev {n : Nat} (anchor i : Fin n) (hne : i ≠ anchor) :
    offset anchor (prev i) + 1 = offset anchor i := by
  have hne' : i.val ≠ anchor.val := fun he => hne (Fin.eq_of_val_eq he)
  have ha := anchor.isLt
  have hi := i.isLt
  unfold offset
  change (if anchor.val ≤ (if i.val = 0 then n - 1 else i.val - 1) then
      (if i.val = 0 then n - 1 else i.val - 1) - anchor.val else
      n - anchor.val + (if i.val = 0 then n - 1 else i.val - 1)) + 1 =
    if anchor.val ≤ i.val then i.val - anchor.val else n - anchor.val + i.val
  by_cases hz : i.val = 0 <;> simp only [hz, if_true, if_false]
  all_goals repeat' split
  all_goals omega

/-- Alternate choices within each run of marked positions, beginning after an unmarked anchor. -/
def chooseLine {n : Nat} (anchor : Fin n) (heavy : Fin n → Bool) : Nat → Bool
  | 0 => false
  | k + 1 => heavy (advance anchor (k + 1)) && !(chooseLine anchor heavy k)

def chosen {n : Nat} (anchor : Fin n) (heavy : Fin n → Bool) (i : Fin n) : Bool :=
  chooseLine anchor heavy (offset anchor i)

theorem chosen_eq {n : Nat} (anchor : Fin n) (heavy : Fin n → Bool)
    (hanchor : heavy anchor = false) (i : Fin n) :
    chosen anchor heavy i = (heavy i && !(chosen anchor heavy (prev i))) := by
  by_cases hi : i = anchor
  · subst i
    simp [chosen, chooseLine, hanchor]
  · unfold chosen
    have hk := offset_prev anchor i hi
    calc
      chooseLine anchor heavy (offset anchor i) =
          chooseLine anchor heavy (offset anchor (prev i) + 1) :=
        congrArg (chooseLine anchor heavy) hk.symm
      _ = _ := by rw [chooseLine, hk, advance_offset]

theorem heavy_of_chosen {n : Nat} {anchor : Fin n} {heavy : Fin n → Bool}
    (hanchor : heavy anchor = false) {i : Fin n} (hi : chosen anchor heavy i = true) :
    heavy i = true := by
  rw [chosen_eq anchor heavy hanchor i, Bool.and_eq_true] at hi
  exact hi.1

theorem prev_not_chosen_of_chosen {n : Nat} {anchor : Fin n} {heavy : Fin n → Bool}
    (hanchor : heavy anchor = false) {i : Fin n} (hi : chosen anchor heavy i = true) :
    chosen anchor heavy (prev i) = false := by
  rw [chosen_eq anchor heavy hanchor i, Bool.and_eq_true] at hi
  cases h : chosen anchor heavy (prev i) <;> simp [h] at hi ⊢

theorem chosen_or_prev_of_heavy {n : Nat} {anchor : Fin n} {heavy : Fin n → Bool}
    (hanchor : heavy anchor = false) {i : Fin n} (hi : heavy i = true) :
    chosen anchor heavy i = true ∨ chosen anchor heavy (prev i) = true := by
  cases h : chosen anchor heavy (prev i)
  · left
    rw [chosen_eq anchor heavy hanchor i, hi, h]
    rfl
  · right
    rfl

end CycleIndex
end OuterplanarStrong
