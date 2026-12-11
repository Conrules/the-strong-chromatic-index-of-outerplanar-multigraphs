import OuterplanarStrong.CycleDegreeThree
import OuterplanarStrong.CycleHeavyMatching
import OuterplanarStrong.CycleReduction

namespace OuterplanarStrong.CycleModel

open CycleIndex RelationColoring

universe u
variable {A : Type u} {n : Nat}

/-- The strong-coloring bound for a cycle with pendant labels, with every
cycle arc represented and maximum weighted degree at most D. -/
theorem colorable (mark : A → Mark n) (l : List A) {D : Nat}
    (hn : 3 ≤ n) (hl : l.Nodup) (hArc : ∀ i, 0 < multiplicity mark l i)
    (hD : 3 ≤ D) (hDegree : ∀ i, degree mark l i ≤ D) :
    Colorable (fun e f => Conflict (mark e) (mark f)) l (3 * D - 2) := by
  classical
  induction D using Nat.strongRecOn generalizing l with
  | ind D ih =>
    by_cases h3 : D = 3
    · subst D
      exact colorable_degreeThree mark l hn hl hArc hDegree
    let kept := select l (Keep mark l)
    have hkept : kept.Nodup := select_nodup hl _
    have hpos (i : Fin n) : 0 < multiplicity mark kept i := by
      change 0 < multiplicity mark (select l (Keep mark l)) i
      rw [multiplicity_keep]
      exact hArc i
    have hmax (i : Fin n) : degree mark kept i ≤ D :=
      Nat.le_trans (degree_keep_le mark l i) (hDegree i)
    have hp (e : A) (he : e ∈ kept) (h : (mark e).arc = false) :
        multiplicity mark kept (prev (mark e).root) = 1 ∧
          multiplicity mark kept (mark e).root = 1 :=
      simple_at_kept_pendant mark l hArc he h
    apply colorable_of_keep mark l hn hl hD hDegree
    change Colorable (fun e f => Conflict (mark e) (mark f)) kept (3 * D - 2)
    by_cases hHeavy : ∀ i, 2 ≤ multiplicity mark kept i
    · have hOnly (e : A) (he : e ∈ kept) : (mark e).arc = true := by
        cases h : (mark e).arc
        · have hsmall := (hp e he h).2
          have hbig := hHeavy (mark e).root
          omega
        · rfl
      exact colorable_all_heavy mark kept hn hkept hD hmax hHeavy hOnly
    · obtain ⟨i,hi⟩ := Classical.not_forall.mp hHeavy
      have hUnit : ∃ j, multiplicity mark kept j = 1 := by
        have hip := hpos i
        exact ⟨i,by omega⟩
      obtain ⟨P,hmatch,hremainingArc,hremainingDegree⟩ :=
        exists_heavy_matching mark kept hn hkept hD hpos hmax hUnit hp
      have hMatch := matching_colorable mark (select kept P) (select_nodup hkept P) hmatch
      have hRest := ih (D - 1) (by omega) (select kept (fun e => ¬ P e))
        (select_nodup hkept _) hremainingArc (by omega) hremainingDegree
      have hc := colorable_of_partition kept P hMatch hRest
      have hk : 3 + (3 * (D - 1) - 2) = 3 * D - 2 := by omega
      simpa only [hk] using hc

end OuterplanarStrong.CycleModel
