import OuterplanarStrong

open OuterplanarStrong

example (D : ℕ) : UniversalBound D (extremalValue D) := universal_bound D
example (D : ℕ) : UniversalBound D (extremalValue D) ∧ Attained D (extremalValue D) :=
  exact_extremal_value D

#print axioms universal_bound
#print axioms exact_extremal_value
#print axioms upper_ge_three
#print axioms upper_two
#print axioms index_le_of_parabolic_drawing
#print axioms Extremal.attains_extremalValue
#print axioms Extremal.counterexample_to_old_bound
#print axioms old_bound_holds_on_five_vertices
#print axioms CycleModel.colorable
#print axioms Multigraph.strongColoring_of_cycleLeafChart
#print axioms Support.outerplanar_iff_hasParabolicDrawing
