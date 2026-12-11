import OuterplanarStrong.Contract

namespace OuterplanarStrong

universe u v

namespace Multigraph

variable {V : Type u} {E : Type v} [Fintype E] (G : Multigraph V E)

theorem exists_strongColoring : ∃ q, G.StrongColoring q :=
  ⟨_,G.strongColoring_card⟩

/-- The least palette size for the conflict relation on labelled edge copies. -/
noncomputable def strongChromaticIndex : ℕ := by
  classical
  exact Nat.find G.exists_strongColoring

theorem strongColoring_index : G.StrongColoring G.strongChromaticIndex := by
  classical
  exact Nat.find_spec G.exists_strongColoring

theorem strongChromaticIndex_le_iff {q : ℕ} :
    G.strongChromaticIndex ≤ q ↔ G.StrongColoring q := by
  classical
  exact ⟨fun h => G.strongColoring_mono h G.strongColoring_index,
    Nat.find_min' G.exists_strongColoring⟩

theorem strongChromaticIndex_eq {q : ℕ}
    (h : G.StrongColoring q) (hLower : ∀ p, G.StrongColoring p → q ≤ p) :
    G.strongChromaticIndex = q :=
  le_antisymm (G.strongChromaticIndex_le_iff.mpr h) (hLower _ G.strongColoring_index)

end Multigraph

theorem universalBound_iff_index_le {D q : ℕ} :
    UniversalBound.{u,v} D q ↔
      ∀ {V : Type u} {E : Type v} [Finite V] [Fintype E] (G : Multigraph V E),
        Support.Outerplanar G.support → (∀ x, G.degree x ≤ D) → G.strongChromaticIndex ≤ q := by
  constructor
  · intro h V E _ _ G hP hD
    exact G.strongChromaticIndex_le_iff.mpr (h G hP hD)
  · intro h V E _ _ G hP hD
    exact G.strongChromaticIndex_le_iff.mp (h G hP hD)

theorem attained_iff_exists_index {D q : ℕ} :
    Attained D q ↔
      ∃ (V E : Type) (_ : Fintype V) (_ : Fintype E) (G : Multigraph V E),
        Support.Outerplanar G.support ∧ (∀ x, G.degree x ≤ D) ∧ G.strongChromaticIndex = q := by
  constructor
  · rintro ⟨V,E,_,_,G,hP,hD,hC,hLower⟩
    exact ⟨V,E,inferInstance,inferInstance,G,hP,hD,G.strongChromaticIndex_eq hC hLower⟩
  · rintro ⟨V,E,_,_,G,hP,hD,hIndex⟩
    refine ⟨V,E,inferInstance,inferInstance,G,hP,hD,hIndex ▸ G.strongColoring_index,?_⟩
    intro p hp
    simpa only [hIndex] using G.strongChromaticIndex_le_iff.mpr hp

end OuterplanarStrong
