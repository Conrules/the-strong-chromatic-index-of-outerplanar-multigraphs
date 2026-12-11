import OuterplanarStrong.CycleMatching

namespace OuterplanarStrong.CycleModel

open CycleIndex RelationColoring

universe u

variable {A : Type u} {n D : Nat} (mark : A → Mark n) (l : List A)

/-- When every cycle group is heavy and no pendants remain, five groups
cover each closed conflict neighborhood. -/
theorem colorable_all_heavy (hn : 3 ≤ n) (hl : l.Nodup) (hD : 3 ≤ D)
    (hDegree : ∀ i, degree mark l i ≤ D)
    (hHeavy : ∀ i, 2 ≤ multiplicity mark l i)
    (hArcs : ∀ e ∈ l, (mark e).arc = true) :
    Colorable (fun e f => Conflict (mark e) (mark f)) l (3 * D - 2) := by
  apply colorable_of_neighbor_bound _ (fun {_ _} => conflict_symm) l _ hl
  intro e he
  let i := (mark e).root
  let roots := [prev (prev i),prev i,i,next i,next (next i)]
  have hCover :
      tally l (fun f => Conflict (mark e) (mark f)) ≤
        multiplicity mark l (prev (prev i)) + multiplicity mark l (prev i) +
        multiplicity mark l i + multiplicity mark l (next i) + multiplicity mark l (next (next i)) := by
    have h := tally_cover l (roots.map (InArc mark)) (P := fun f => Conflict (mark e) (mark f))
      (fun f hf hConf => by
        have hRoot : (mark f).root ∈ roots := by
          simpa only [roots,i,List.mem_cons,List.not_mem_nil,or_false] using root_span_of_conflict hConf
        refine ⟨InArc mark (mark f).root, List.mem_map.mpr ⟨_,hRoot,rfl⟩, ?_⟩
        exact ⟨rfl,hArcs f hf⟩)
    simpa only [roots,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,
      Nat.add_zero, multiplicity, Nat.add_assoc] using h
  have hn' : 2 ≤ n := by omega
  have hp := hDegree (prev i)
  have h₁ := hDegree (next i)
  have h₂ := hDegree (next (next i))
  rw [degree_eq mark hn'] at hp h₁ h₂
  simp only [prev_next] at h₁ h₂
  have hHeavyNext := hHeavy (next i)
  have hNeighbors := neighbors_length_add_one mark l hl he
  omega

/-- Preserve every cycle copy and only pendants whose two incident cycle
groups have total multiplicity at most two. -/
def Keep (e : A) : Prop :=
  (mark e).arc = true ∨
    multiplicity mark l (prev (mark e).root) + multiplicity mark l (mark e).root ≤ 2

theorem multiplicity_keep (i : Fin n) :
    multiplicity mark (select l (Keep mark l)) i = multiplicity mark l i := by
  unfold multiplicity
  rw [tally_select]
  apply tally_congr
  intro e _
  exact ⟨And.right, fun h => ⟨Or.inl h.2,h⟩⟩

theorem degree_keep_le (i : Fin n) :
    degree mark (select l (Keep mark l)) i ≤ degree mark l i :=
  tally_nested l (Keep mark l) (fun e => (mark e).Has i)

theorem simple_at_kept_pendant (hArc : ∀ i, 0 < multiplicity mark l i)
    {e : A} (he : e ∈ select l (Keep mark l)) (hPend : (mark e).arc = false) :
    multiplicity mark (select l (Keep mark l)) (prev (mark e).root) = 1 ∧
      multiplicity mark (select l (Keep mark l)) (mark e).root = 1 := by
  have hKeep := (mem_select.mp he).2
  unfold Keep at hKeep
  rw [hPend] at hKeep
  have h := hKeep.resolve_left (by decide)
  have h₁ := hArc (prev (mark e).root)
  have h₂ := hArc (mark e).root
  rw [multiplicity_keep,multiplicity_keep]
  omega

private theorem pendant_tally_bound {e : A} (he : (mark e).arc = false) :
    tally l (fun f => Conflict (mark e) (mark f)) ≤
      multiplicity mark l (prev (prev (mark e).root)) +
      multiplicity mark l (prev (mark e).root) +
      multiplicity mark l (mark e).root +
      multiplicity mark l (next (mark e).root) +
      pendantCount mark l (prev (mark e).root) +
      pendantCount mark l (mark e).root +
      pendantCount mark l (next (mark e).root) := by
  let i := (mark e).root
  let rootsArc := [prev (prev i),prev i,i,next i]
  let rootsPendant := [prev i,i,next i]
  have hb := tally_cover l
    (rootsArc.map (InArc mark) ++ rootsPendant.map (Pendant mark))
    (P := fun f => Conflict (mark e) (mark f)) (fun f _ hConf => by
      obtain ⟨x,y,hx,hy,hNear⟩ := hConf
      have hx' : x = i := by simpa [Mark.Has,he,i] using hx
      rw [hx'] at hNear
      cases hf : (mark f).arc with
      | false =>
        have hroot : y = (mark f).root := by simpa [Mark.Has,hf] using hy
        have hRoot : (mark f).root ∈ rootsPendant := by
          have h := hNear
          unfold Near at h
          rw [hroot] at h
          simpa only [rootsPendant,List.mem_cons,List.not_mem_nil,or_false,or_left_comm] using h
        exact ⟨Pendant mark (mark f).root,
          List.mem_append_right _ (List.mem_map.mpr ⟨_,hRoot,rfl⟩),⟨rfl,hf⟩⟩
      | true =>
        have hroot := root_eq_or_prev_of_has hy
        have hRoot : (mark f).root ∈ rootsArc := by
          simp only [rootsArc,List.mem_cons,List.not_mem_nil,or_false]
          rcases hNear with h | h | h <;> rcases hroot with h' | h'
          all_goals simp [h',h]
        exact ⟨InArc mark (mark f).root,
          List.mem_append_left _ (List.mem_map.mpr ⟨_,hRoot,rfl⟩),⟨rfl,hf⟩⟩)
  simpa only [rootsArc,rootsPendant,i,List.map_append,List.map_cons,List.map_nil,
    List.cons_append,List.nil_append,List.sum_cons,List.sum_nil,Nat.add_zero,
    multiplicity,pendantCount,Nat.add_assoc] using hb

/-- Reinsert all deleted pendant copies with their original conflicts. -/
theorem colorable_of_keep (hn : 3 ≤ n) (hl : l.Nodup) (hD : 3 ≤ D)
    (hDegree : ∀ i, degree mark l i ≤ D)
    (hc : Colorable (fun e f => Conflict (mark e) (mark f)) (select l (Keep mark l)) (3 * D - 2)) :
    Colorable (fun e f => Conflict (mark e) (mark f)) l (3 * D - 2) := by
  apply extend_coloring (fun {_ _} => conflict_symm) l (Keep mark l) _ hl hc
  intro e he hno
  let i := (mark e).root
  have hnoArc : (mark e).arc ≠ true := fun h => hno (Or.inl h)
  have hfalse : (mark e).arc = false := by
    cases h : (mark e).arc
    · rfl
    · exact (hnoArc h).elim
  have hSum : ¬ (multiplicity mark l (prev i) + multiplicity mark l i ≤ 2) :=
    fun h => hno (Or.inr h)
  have hCover := pendant_tally_bound mark l hfalse
  change tally l (fun f => Conflict (mark e) (mark f)) ≤
    multiplicity mark l (prev (prev i)) + multiplicity mark l (prev i) + multiplicity mark l i +
    multiplicity mark l (next i) + pendantCount mark l (prev i) + pendantCount mark l i +
    pendantCount mark l (next i) at hCover
  have hn' : 2 ≤ n := by omega
  have hp := hDegree (prev i)
  have h₀ := hDegree i
  have h₁ := hDegree (next i)
  rw [degree_eq mark hn'] at hp h₀ h₁
  simp only [prev_next] at h₁
  have hNeighbors := neighbors_length_add_one mark l hl he
  omega

end OuterplanarStrong.CycleModel
