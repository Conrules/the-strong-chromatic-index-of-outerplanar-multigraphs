import OuterplanarStrong.ReductionDriver
import OuterplanarStrong.Extremal
import OuterplanarStrong.SmallDegree
import OuterplanarStrong.Index
import OuterplanarStrong.SupportGeometry

namespace OuterplanarStrong

universe u v

/-- The exact upper bound applies uniformly to every finite vertex and edge-copy type. -/
theorem universal_bound (D : ℕ) : UniversalBound.{u,v} D (extremalValue D) := by
  rcases D with _ | _ | _ | d
  · exact upper_zero
  · exact upper_one
  · exact upper_two
  · exact upper_ge_three (by omega)

/-- The upper bound and a graph attaining it for every degree cap. -/
theorem exact_extremal_value (D : ℕ) :
    UniversalBound.{u,v} D (extremalValue D) ∧ Attained D (extremalValue D) :=
  ⟨universal_bound D, Extremal.attains_extremalValue D⟩

theorem index_le_of_parabolic_drawing {V : Type u} {E : Type v} [Finite V] [Fintype E]
    (G : Multigraph V E) (D : ℕ) (out : Support.HasParabolicDrawing G.support)
    (hD : ∀ x, G.degree x ≤ D) : G.strongChromaticIndex ≤ extremalValue D :=
  G.strongChromaticIndex_le_iff.mpr
    (universal_bound D G (Support.outerplanar_of_hasParabolicDrawing out) hD)

end OuterplanarStrong
