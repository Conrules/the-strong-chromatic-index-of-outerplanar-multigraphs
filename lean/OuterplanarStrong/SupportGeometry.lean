import OuterplanarStrong.SupportEmbedding
import Mathlib.Analysis.Convex.Segment
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination

namespace OuterplanarStrong.Support

/-! The straight-line drawing characterization is adapted from the workspace's
LiLiLiu/ParabolicDrawing.lean. -/

/-- A convex placement whose chord intersections can be checked algebraically. -/
noncomputable def parabolicVertex (x : ℝ) : ℝ × ℝ := (x, x ^ 2)

private def secant (a b x : ℝ) : ℝ := (a + b) * x - a * b

private theorem openSegment_parabolic_sorted {a b x y : ℝ} (ab : a < b) :
    (x, y) ∈ openSegment ℝ (parabolicVertex a) (parabolicVertex b) ↔
      a < x ∧ x < b ∧ y = secant a b x := by
  constructor
  · rintro ⟨s, t, hs, ht, sum, point⟩
    have hx : s * a + t * b = x := congrArg Prod.fst point
    have hy : s * a ^ 2 + t * b ^ 2 = y := congrArg Prod.snd point
    have right : x - a = t * (b - a) := by linear_combination -hx + a * sum
    have left : b - x = s * (b - a) := by linear_combination hx - b * sum
    refine ⟨sub_pos.mp ?_, sub_pos.mp ?_, ?_⟩
    · rw [right]
      exact mul_pos ht (sub_pos.mpr ab)
    · rw [left]
      exact mul_pos hs (sub_pos.mpr ab)
    · unfold secant
      linear_combination -hy + (a + b) * hx - a * b * sum
  · rintro ⟨ax, xb, rfl⟩
    let s := (b - x) / (b - a)
    let t := (x - a) / (b - a)
    have gap := sub_pos.mpr ab
    refine ⟨s, t, div_pos (sub_pos.mpr xb) gap, div_pos (sub_pos.mpr ax) gap, ?_, ?_⟩
    · dsimp [s, t]
      field_simp
      ring
    · apply Prod.ext
      · change s * a + t * b = x
        dsimp [s, t]
        field_simp
        ring
      · change s * a ^ 2 + t * b ^ 2 = secant a b x
        dsimp [s, t, secant]
        field_simp
        ring

private theorem secant_sub_parabola (a b x : ℝ) :
    secant a b x - x ^ 2 = (x - a) * (b - x) := by
  unfold secant
  ring

theorem parabolicVertex_not_mem_openSegment {a b x : ℝ} (ab : a ≠ b) :
    parabolicVertex x ∉ openSegment ℝ (parabolicVertex a) (parabolicVertex b) := by
  wlog ab' : a < b generalizing a b
  · rw [openSegment_symm]
    exact this ab.symm (lt_of_le_of_ne (le_of_not_gt ab') ab.symm)
  intro mem
  obtain ⟨ax, xb, onLine⟩ := (openSegment_parabolic_sorted ab').mp mem
  have positive := mul_pos (sub_pos.mpr ax) (sub_pos.mpr xb)
  rw [← secant_sub_parabola, ← onLine, sub_self] at positive
  exact (lt_irrefl _) positive

/-- The tangent line at a vertex supports the placement strictly at that vertex. -/
theorem parabolicVertex_strict_tangent {a b : ℝ} (different : a ≠ b) :
    (parabolicVertex a).2 - 2 * a * (parabolicVertex a).1 <
      (parabolicVertex b).2 - 2 * a * (parabolicVertex b).1 := by
  have square := sq_pos_of_ne_zero (sub_ne_zero.mpr different.symm)
  dsimp [parabolicVertex]
  nlinarith only [square]

private theorem nested_secants {a b c d x : ℝ}
    (ac : a < c) (cd : c < d) (db : d < b) (cx : c < x) (xd : x < d) :
    secant c d x < secant a b x := by
  have left := mul_pos (sub_pos.mpr ac) (sub_pos.mpr (cd.trans db))
  have right := mul_pos (sub_pos.mpr (ac.trans cd)) (sub_pos.mpr db)
  have positive := add_pos (mul_pos (sub_pos.mpr xd) left) (mul_pos (sub_pos.mpr cx) right)
  have identity :
      (d - c) * (secant a b x - secant c d x) =
        (d - x) * ((c - a) * (b - c)) + (x - c) * ((d - a) * (b - d)) := by
    unfold secant
    ring
  rw [← identity] at positive
  exact sub_pos.mp ((mul_pos_iff_of_pos_left (sub_pos.mpr cd)).mp positive)

private theorem secants_meet_of_alternation {a b c d : ℝ}
    (ac : a < c) (cb : c < b) (bd : b < d) :
    ∃ x, c < x ∧ x < b ∧ secant a b x = secant c d x := by
  let diff (x : ℝ) := secant a b x - secant c d x
  have atC : 0 < diff c := by
    have hc : secant c d c = c ^ 2 := by unfold secant; ring
    simp only [diff, hc, secant_sub_parabola]
    exact mul_pos (sub_pos.mpr ac) (sub_pos.mpr cb)
  have atB : diff b < 0 := by
    have hb : secant a b b = b ^ 2 := by unfold secant; ring
    have positive := mul_pos (sub_pos.mpr cb) (sub_pos.mpr bd)
    rw [← secant_sub_parabola] at positive
    dsimp [diff]
    rw [hb]
    exact sub_neg.mpr (sub_pos.mp positive)
  let gap := diff c - diff b
  have hgap : 0 < gap := sub_pos.mpr (atB.trans atC)
  let w := diff c / gap
  have positive : 0 < w := div_pos atC hgap
  have below : w < 1 := (div_lt_one hgap).mpr (lt_sub_iff_add_lt.mpr (by linarith))
  let x := c + w * (b - c)
  have cx : c < x := lt_add_of_pos_right c (mul_pos positive (sub_pos.mpr cb))
  have xb : x < b := by
    have shorter := mul_lt_mul_of_pos_right below (sub_pos.mpr cb)
    dsimp [x]
    rw [one_mul] at shorter
    linarith
  refine ⟨x, cx, xb, sub_eq_zero.mp ?_⟩
  have affine : diff x = diff c + w * (diff b - diff c) := by
    dsimp [x, diff, secant]
    ring
  change diff x = 0
  rw [affine, show diff b - diff c = -gap by dsimp [gap]; ring]
  dsimp [w]
  field_simp
  ring

/-- With sorted, disjoint endpoints, two open chords intersect precisely
when the intervals have alternating ends. -/
theorem parabolic_openChords_meet_sorted {a b c d : ℝ}
    (ab : a < b) (cd : c < d) (ac : a < c) (bd : b ≠ d) :
    (∃ z, z ∈ openSegment ℝ (parabolicVertex a) (parabolicVertex b) ∧
      z ∈ openSegment ℝ (parabolicVertex c) (parabolicVertex d)) ↔ c < b ∧ b < d := by
  constructor
  · rintro ⟨⟨x, y⟩, first, second⟩
    obtain ⟨_, xb, lineA⟩ := (openSegment_parabolic_sorted ab).mp first
    obtain ⟨cx, xd, lineB⟩ := (openSegment_parabolic_sorted cd).mp second
    refine ⟨cx.trans xb, lt_of_not_ge ?_⟩
    intro db
    exact (ne_of_lt (nested_secants ac cd (lt_of_le_of_ne db bd.symm) cx xd)) (lineB.symm.trans lineA)
  · rintro ⟨cb, bd⟩
    obtain ⟨x, cx, xb, eq⟩ := secants_meet_of_alternation ac cb bd
    exact ⟨(x, secant a b x), (openSegment_parabolic_sorted ab).mpr ⟨ac.trans cx, xb, rfl⟩,
      (openSegment_parabolic_sorted cd).mpr ⟨cx, xb.trans bd, eq⟩⟩

private def Alternates (a b c d : ℝ) : Prop :=
  min a b < min c d ∧ min c d < max a b ∧ max a b < max c d ∨
  min c d < min a b ∧ min a b < max c d ∧ max c d < max a b

private theorem secant_sorted (a b : ℝ) :
    openSegment ℝ (parabolicVertex a) (parabolicVertex b) =
      openSegment ℝ (parabolicVertex (min a b)) (parabolicVertex (max a b)) := by
  rcases le_total a b with le | le
  · rw [min_eq_left le, max_eq_right le]
  · rw [min_eq_right le, max_eq_left le, openSegment_symm]

private theorem extremes_ne {a b c d : ℝ}
    (ac : a ≠ c) (ad : a ≠ d) (bc : b ≠ c) (bd : b ≠ d) :
    min a b ≠ min c d ∧ max a b ≠ max c d := by
  rcases le_total a b with ab | ab <;> rcases le_total c d with cd | cd <;>
    simp [ab, cd, ac, ad, bc, bd]

private theorem parabolic_openChords_meet {a b c d : ℝ} (ab : a ≠ b) (cd : c ≠ d)
    (ac : a ≠ c) (ad : a ≠ d) (bc : b ≠ c) (bd : b ≠ d) :
    (∃ z, z ∈ openSegment ℝ (parabolicVertex a) (parabolicVertex b) ∧
      z ∈ openSegment ℝ (parabolicVertex c) (parabolicVertex d)) ↔ Alternates a b c d := by
  rw [secant_sorted a b, secant_sorted c d]
  have length (x y : ℝ) (ne : x ≠ y) : min x y < max x y := by
    rcases lt_or_gt_of_ne ne with lt | gt
    · simpa [min_eq_left lt.le, max_eq_right lt.le] using lt
    · simpa [min_eq_right gt.le, max_eq_left gt.le] using gt
  rcases extremes_ne ac ad bc bd with ⟨starts, ends⟩
  rcases lt_or_gt_of_ne starts with ordered | ordered
  · rw [parabolic_openChords_meet_sorted (length _ _ ab) (length _ _ cd) ordered ends]
    simp [Alternates, ordered, not_lt_of_gt ordered]
  · simp_rw [and_comm (a := _ ∈ openSegment ℝ (parabolicVertex (min a b)) (parabolicVertex (max a b)))]
    rw [parabolic_openChords_meet_sorted (length _ _ cd) (length _ _ ab) ordered ends.symm]
    simp [Alternates, ordered, not_lt_of_gt ordered]

private theorem openSegment_parabolic_line {a b : ℝ} {z : ℝ × ℝ} (ab : a ≠ b)
    (mem : z ∈ openSegment ℝ (parabolicVertex a) (parabolicVertex b)) :
    z.1 ≠ a ∧ z.2 = secant a b z.1 := by
  obtain ⟨x, y⟩ := z
  rcases lt_or_gt_of_ne ab with increasing | decreasing
  · obtain ⟨ax, _, line⟩ := (openSegment_parabolic_sorted increasing).mp mem
    exact ⟨ne_of_gt ax, line⟩
  · rw [openSegment_symm] at mem
    obtain ⟨_, xa, line⟩ := (openSegment_parabolic_sorted decreasing).mp mem
    exact ⟨ne_of_lt xa, by simpa only [secant, add_comm b a, mul_comm b a] using line⟩

theorem parabolic_openChords_shared_disjoint {a b c : ℝ}
    (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c) :
    Disjoint (openSegment ℝ (parabolicVertex a) (parabolicVertex b))
      (openSegment ℝ (parabolicVertex a) (parabolicVertex c)) := by
  apply Set.disjoint_left.mpr
  intro z first second
  obtain ⟨away, lineA⟩ := openSegment_parabolic_line ab first
  obtain ⟨_, lineB⟩ := openSegment_parabolic_line ac second
  unfold secant at lineA lineB
  have product : (b - c) * (z.1 - a) = 0 := by linear_combination lineB - lineA
  exact mul_ne_zero (sub_ne_zero.mpr bc) (sub_ne_zero.mpr away) product

/-- A drawing on the parabola with vertices disjoint from the interiors of
the edges and with disjoint open chords for distinct edges. -/
def HasParabolicDrawing {V : Type*} (G : SimpleGraph V) : Prop :=
  ∃ p : V ↪ ℝ,
    (∀ ⦃u v⦄, G.Adj u v → ∀ w,
      parabolicVertex (p w) ∉ openSegment ℝ (parabolicVertex (p u)) (parabolicVertex (p v))) ∧
    (∀ ⦃u v x y⦄, G.Adj u v → G.Adj x y → ¬ ((u = x ∧ v = y) ∨ (u = y ∧ v = x)) →
      Disjoint (openSegment ℝ (parabolicVertex (p u)) (parabolicVertex (p v)))
        (openSegment ℝ (parabolicVertex (p x)) (parabolicVertex (p y))))

theorem Outerplanar.hasParabolicDrawing {V : Type*} {G : SimpleGraph V} (out : Outerplanar G) :
    HasParabolicDrawing G := by
  obtain ⟨n, labels, noncrossing⟩ := out
  let p : V ↪ ℝ :=
    ⟨fun v => ((labels v).val : ℝ),
      fun a b same => labels.injective (Fin.ext (by
        change ((labels a).val : ℝ) = ((labels b).val : ℝ) at same
        exact_mod_cast same))⟩
  refine ⟨p, fun u v edge w => parabolicVertex_not_mem_openSegment (p.injective.ne edge.ne), ?_⟩
  intro u v x y first second distinct
  by_cases ux : u = x
  · subst x
    exact parabolic_openChords_shared_disjoint (p.injective.ne first.ne) (p.injective.ne second.ne)
      (p.injective.ne (fun equal => distinct (Or.inl ⟨rfl, equal⟩)))
  by_cases uy : u = y
  · subst y
    rw [openSegment_symm ℝ (parabolicVertex (p x)) (parabolicVertex (p u))]
    exact parabolic_openChords_shared_disjoint (p.injective.ne first.ne) (p.injective.ne second.ne.symm)
      (p.injective.ne (fun equal => distinct (Or.inr ⟨rfl, equal⟩)))
  by_cases vx : v = x
  · subst x
    rw [openSegment_symm ℝ (parabolicVertex (p u)) (parabolicVertex (p v))]
    exact parabolic_openChords_shared_disjoint (p.injective.ne first.ne.symm) (p.injective.ne second.ne)
      (p.injective.ne uy)
  by_cases vy : v = y
  · subst y
    rw [openSegment_symm ℝ (parabolicVertex (p u)) (parabolicVertex (p v)),
      openSegment_symm ℝ (parabolicVertex (p x)) (parabolicVertex (p v))]
    exact parabolic_openChords_shared_disjoint (p.injective.ne first.ne.symm) (p.injective.ne second.ne.symm)
      (p.injective.ne ux)
  apply Set.disjoint_left.mpr
  intro z onFirst onSecond
  have alternating := (parabolic_openChords_meet (p.injective.ne first.ne) (p.injective.ne second.ne)
    (p.injective.ne ux) (p.injective.ne uy) (p.injective.ne vx) (p.injective.ne vy)).mp
      ⟨z, onFirst, onSecond⟩
  apply noncrossing first second
  change Alternates ((labels u).val : ℝ) ((labels v).val : ℝ)
    ((labels x).val : ℝ) ((labels y).val : ℝ) at alternating
  simpa only [Alternates, Crosses, ← Nat.cast_min, ← Nat.cast_max, Nat.cast_lt] using alternating

theorem outerplanar_of_hasParabolicDrawing {V : Type*} [Finite V] {G : SimpleGraph V}
    (drawing : HasParabolicDrawing G) : Outerplanar G := by
  obtain ⟨p, _, separated⟩ := drawing
  let S := Set.range p
  let order := Equiv.ofInjective p p.injective
  let _ : Fintype S := Fintype.ofFinite S
  let arrange := Fintype.orderIsoFinOfCardEq S (rfl : Fintype.card S = Fintype.card S)
  let label : V ↪ Fin (Fintype.card S) := (order.trans arrange.symm.toEquiv).toEmbedding
  have placed {u v : V} : (label u).val < (label v).val ↔ p u < p v := by
    change arrange.symm (order u) < arrange.symm (order v) ↔ p u < p v
    exact arrange.symm.lt_iff_lt
  have between (a b c d : V) : Crosses (label a).val (label b).val (label c).val (label d).val ↔
      Alternates (p a) (p b) (p c) (p d) := by
    have sameMin (u v : V) :
        (label (if p u ≤ p v then u else v)).val = min (label u).val (label v).val ∧
        p (if p u ≤ p v then u else v) = min (p u) (p v) := by
      by_cases h : p u ≤ p v
      · have hl : (label u).val ≤ (label v).val := le_of_not_gt (fun gt => not_lt_of_ge h (placed.mp gt))
        simp [h, min_eq_left hl]
      · have hl : (label v).val ≤ (label u).val := (placed.mpr (lt_of_not_ge h)).le
        simp [h, min_eq_right hl, min_eq_right (lt_of_not_ge h).le]
    have sameMax (u v : V) :
        (label (if p u ≤ p v then v else u)).val = max (label u).val (label v).val ∧
        p (if p u ≤ p v then v else u) = max (p u) (p v) := by
      by_cases h : p u ≤ p v
      · have hl : (label u).val ≤ (label v).val := le_of_not_gt (fun gt => not_lt_of_ge h (placed.mp gt))
        simp [h, max_eq_right hl]
      · have hl : (label v).val ≤ (label u).val := (placed.mpr (lt_of_not_ge h)).le
        simp [h, max_eq_left hl, max_eq_left (lt_of_not_ge h).le]
    unfold Crosses Alternates
    rw [← (sameMin a b).1, ← (sameMax a b).1, ← (sameMin c d).1, ← (sameMax c d).1,
      ← (sameMin a b).2, ← (sameMax a b).2, ← (sameMin c d).2, ← (sameMax c d).2]
    simp only [placed]
  refine ⟨Fintype.card S, label, ?_⟩
  intro u v x y hu hv alternating
  have distinct {a b c d : ℕ} (crossing : Crosses a b c d) :
      a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d := by
    unfold Crosses at crossing
    by_cases ab : a ≤ b <;> by_cases cd : c ≤ d <;>
      simp only [Nat.min_def, Nat.max_def, ab, cd, if_true, if_false] at crossing <;> omega
  obtain ⟨lux, luy, lvx, lvy⟩ := distinct alternating
  have notEqual {a b : V} (different : (label a).val ≠ (label b).val) : a ≠ b :=
    fun eq => different (congrArg (fun t => (label t).val) eq)
  have ux := notEqual lux
  have uy := notEqual luy
  have vx := notEqual lvx
  have vy := notEqual lvy
  obtain ⟨z, first, second⟩ := (parabolic_openChords_meet (p.injective.ne hu.ne) (p.injective.ne hv.ne)
      (p.injective.ne ux) (p.injective.ne uy) (p.injective.ne vx) (p.injective.ne vy)).mpr
      ((between u v x y).mp alternating)
  exact Set.disjoint_left.mp (separated hu hv (fun eq => eq.elim
    (fun aligned => ux aligned.1) (fun reversed => uy reversed.1))) first second

theorem outerplanar_iff_hasParabolicDrawing {V : Type*} [Finite V] (G : SimpleGraph V) :
    Outerplanar G ↔ HasParabolicDrawing G :=
  ⟨Outerplanar.hasParabolicDrawing, outerplanar_of_hasParabolicDrawing⟩

end OuterplanarStrong.Support
