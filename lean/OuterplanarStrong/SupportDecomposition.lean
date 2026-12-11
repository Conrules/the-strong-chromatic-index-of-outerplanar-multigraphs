import OuterplanarStrong.SupportEmbedding

namespace OuterplanarStrong.Support

variable {V : Type*} {H : SimpleGraph V}

/-- The edge is consecutive in the circular chart, in one of the two directions. -/
def Rim {n : ℕ} (i j : Fin n) : Prop :=
  j = ringNext i ∨ i = ringNext j

theorem rim_symm {n : ℕ} {i j : Fin n} :
    Rim i j ↔ Rim j i :=
  or_comm

private theorem rim_iff {n : ℕ} (i j : Fin n) :
    Rim i j ↔ i.val + 1 = j.val ∨ j.val + 1 = i.val ∨
      (i.val = 0 ∧ j.val + 1 = n) ∨ (j.val = 0 ∧ i.val + 1 = n) := by
  have hi := i.isLt
  have hj := j.isLt
  unfold Rim ringNext
  simp only [Fin.ext_iff]
  split <;> split <;> simp only <;> omega

/-- A two-vertex separator whose boundary is an edge and whose two sides
each contain an internal edge. -/
structure EdgeSeparator (H : SimpleGraph V) where
  x : V
  y : V
  xy : H.Adj x y
  side : V → Bool
  separate : ∀ ⦃u v⦄, H.Adj u v → u ≠ x → u ≠ y → v ≠ x → v ≠ y →
    side u = side v
  internal : ∀ b : Bool, ∃ u v, H.Adj u v ∧ u ≠ x ∧ u ≠ y ∧ v ≠ x ∧ v ≠ y ∧
    side u = b ∧ side v = b

/-- A vertex of support degree exactly two whose neighbors are adjacent. -/
structure TriangleEar (H : SimpleGraph V) where
  v : V
  x : V
  y : V
  vx : H.Adj v x
  vy : H.Adj v y
  xy : H.Adj x y
  neighbors : ∀ ⦃w⦄, H.Adj v w → w = x ∨ w = y

private noncomputable def rotated {n : ℕ} (p : V ≃ Fin n) (k : ℕ) (hk : k ≤ n) : V ≃ Fin n :=
  p.trans (Equiv.ofBijective (rotateChart n k hk)
    ⟨(rotateChart n k hk).injective, Finite.surjective_of_injective (rotateChart n k hk).injective⟩)

private theorem val_rotated {n : ℕ} (p : V ≃ Fin n) {k : ℕ} (hk : k ≤ n) (v : V) :
    (rotated p k hk v).val = rotateNat n k (p v).val :=
  rfl

private theorem rotated_noncrossing {n : ℕ} (p : V ≃ Fin n) (nc : Noncrossing H p)
    {k : ℕ} (hk : k ≤ n) : Noncrossing H (rotated p k hk) :=
  nc.rotate k hk

private theorem crosses_sorted {a b c d : ℕ} (ac : a < c) (cb : c < b) (bd : b < d) :
    Crosses a b c d := by
  unfold Crosses
  rw [min_eq_left (ac.trans cb).le, max_eq_right (ac.trans cb).le,
    min_eq_left (cb.trans bd).le, max_eq_right (cb.trans bd).le]
  exact Or.inl ⟨ac, cb, bd⟩

private theorem next_of_lt {n : ℕ} {i : Fin n} (h : i.val + 1 < n) :
    (ringNext i).val = i.val + 1 := by
  simp [ringNext, h]

private theorem step_adj [Finite V] {n : ℕ} (p : V ≃ Fin n) (nc : Noncrossing H p)
    (hc : TwoConnected H) {u v : V} (hv : (p u).val + 1 = (p v).val) : H.Adj u v := by
  have eq : ringNext (p u) = p v := by
    apply Fin.ext
    rw [next_of_lt (hv ▸ (p v).isLt), hv]
  simpa only [eq, Equiv.symm_apply_apply] using ring_edges_of_noncrossing p nc hc (p u)

private theorem no_across [Finite V] {n : ℕ} (p : V ≃ Fin n) (nc : Noncrossing H p)
    {x y u v : V} (xy : H.Adj x y) (hx : (p x).val = 0)
    (h0 : 0 < (p u).val) (hu : (p u).val < (p y).val) (hv : (p y).val < (p v).val) :
    ¬ H.Adj u v := by
  intro uv
  exact nc xy uv (crosses_sorted (hx ▸ h0) hu hv)

private theorem short_chord [Finite V] {n : ℕ} (p : V ≃ Fin n) (nc : Noncrossing H p)
    (hc : TwoConnected H) {x y : V} (xy : H.Adj x y)
    (hx : (p x).val = 0) (hy : (p y).val = 2) : Nonempty (TriangleEar H) := by
  let j : Fin n := ⟨1, by have h := (p y).isLt; omega⟩
  let v := p.symm j
  have hv : (p v).val = 1 := congrArg Fin.val (p.apply_symm_apply j)
  refine ⟨⟨v, x, y, (step_adj p nc hc (by omega)).symm, step_adj p nc hc (by omega), xy, ?_⟩⟩
  intro w vw
  by_contra! he
  have hxw : (p w).val ≠ 0 := fun eq => he.1 (p.injective (Fin.ext (eq.trans hx.symm)))
  have hyw : (p w).val ≠ 2 := fun eq => he.2 (p.injective (Fin.ext (eq.trans hy.symm)))
  have hvw : (p w).val ≠ 1 := fun eq => vw.ne (p.injective (Fin.ext (hv.trans eq.symm)))
  exact no_across p nc xy hx (by omega) (by omega) (by omega) vw

private theorem long_chord [Finite V] {n : ℕ} (p : V ≃ Fin n) (nc : Noncrossing H p)
    (hc : TwoConnected H) {x y : V} (xy : H.Adj x y) (hx : (p x).val = 0)
    (hy : 3 ≤ (p y).val) (hn : (p y).val + 3 ≤ n) : Nonempty (EdgeSeparator H) := by
  let side (u : V) : Bool := decide ((p u).val < (p y).val)
  refine ⟨⟨x, y, xy, side, ?_, ?_⟩⟩
  · intro u v uv ux uy vx vy
    have hu0 : 0 < (p u).val := by
      have hne : (p u).val ≠ (p x).val := fun eq => ux (p.injective (Fin.ext eq))
      omega
    have hv0 : 0 < (p v).val := by
      have hne : (p v).val ≠ (p x).val := fun eq => vx (p.injective (Fin.ext eq))
      omega
    have hux : (p u).val ≠ (p y).val := fun eq => uy (p.injective (Fin.ext eq))
    have hvx : (p v).val ≠ (p y).val := fun eq => vy (p.injective (Fin.ext eq))
    by_cases hu : (p u).val < (p y).val <;> by_cases hv : (p v).val < (p y).val
    · simp only [side, hu, hv]
    · exact (no_across p nc xy hx hu0 hu (by omega) uv).elim
    · exact (no_across p nc xy hx hv0 hv (by omega) uv.symm).elim
    · simp only [side, hu, hv]
  · intro b
    have pair {s t : ℕ} (hs : s < n) (ht : t < n) (hstep : s + 1 = t)
        (hsx : s ≠ 0) (hsy : s ≠ (p y).val) (htx : t ≠ 0) (hty : t ≠ (p y).val)
        (hbs : decide (s < (p y).val) = b) (hbt : decide (t < (p y).val) = b) :
        ∃ u v, H.Adj u v ∧ u ≠ x ∧ u ≠ y ∧ v ≠ x ∧ v ≠ y ∧
          side u = b ∧ side v = b := by
      let u := p.symm (⟨s, hs⟩ : Fin n)
      let v := p.symm (⟨t, ht⟩ : Fin n)
      have hu : (p u).val = s := congrArg Fin.val (p.apply_symm_apply _)
      have hv : (p v).val = t := congrArg Fin.val (p.apply_symm_apply _)
      refine ⟨u, v, step_adj p nc hc (by omega), ?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro eq
        exact hsx (hu.symm.trans (eq ▸ hx))
      · intro eq
        exact hsy (hu.symm.trans (congrArg (fun w => (p w).val) eq))
      · intro eq
        exact htx (hv.symm.trans (eq ▸ hx))
      · intro eq
        exact hty (hv.symm.trans (congrArg (fun w => (p w).val) eq))
      · simpa only [side, hu] using hbs
      · simpa only [side, hv] using hbt
    cases b
    · exact pair (s := (p y).val + 1) (t := (p y).val + 2) (by omega) (by omega) rfl
        (by omega) (by omega) (by omega) (by omega)
        (by simp) (by simp)
    · exact pair (s := 1) (t := 2) (by omega) (by omega) rfl
        (by omega) (by omega) (by omega) (by omega)
        (by simp; omega) (by simp; omega)

private theorem chord_cases [Finite V] {n : ℕ} (p : V ≃ Fin n) (nc : Noncrossing H p)
    (hc : TwoConnected H) :
    ∀ ⦃x y⦄, H.Adj x y → ¬ Rim (p x) (p y) →
      Nonempty (EdgeSeparator H) ∨ Nonempty (TriangleEar H) := by
  have sorted {x y : V} (xy : H.Adj x y) (nr : ¬ Rim (p x) (p y))
      (hxy : (p x).val < (p y).val) :
      Nonempty (EdgeSeparator H) ∨ Nonempty (TriangleEar H) := by
    have nx := (p x).isLt
    have ny := (p y).isLt
    rw [rim_iff] at nr
    have hmin : 2 ≤ (p y).val - (p x).val := by omega
    have hmax : (p y).val - (p x).val + 2 ≤ n := by omega
    let q := rotated p (p x).val nx.le
    have nq : Noncrossing H q := rotated_noncrossing p nc nx.le
    have qx : (q x).val = 0 := by simp [q, val_rotated, rotateNat]
    have qy : (q y).val = (p y).val - (p x).val := by
      simp [q, val_rotated, rotateNat, Nat.not_lt_of_ge hxy.le]
    by_cases short : (q y).val = 2
    · exact Or.inr (short_chord q nq hc xy qx short)
    by_cases short' : (q y).val + 2 = n
    · let r := rotated p (p y).val ny.le
      have rnc : Noncrossing H r := rotated_noncrossing p nc ny.le
      have ry : (r y).val = 0 := by simp [r, val_rotated, rotateNat]
      have rx : (r x).val = 2 := by
        simp only [r, val_rotated, rotateNat, hxy, if_true]
        omega
      exact Or.inr (short_chord r rnc hc xy.symm ry rx)
    · exact Or.inl (long_chord q nq hc xy qx (by omega) (by omega))
  intro x y adj nr
  rcases lt_trichotomy (p x).val (p y).val with h | h | h
  · exact sorted adj nr h
  · exact (adj.ne (p.injective (Fin.ext h))).elim
  · exact sorted adj.symm (fun rim => nr (rim_symm.mp rim)) h

/-- The support of a two-connected outerplanar graph is either its rim,
contains a separating chord with internal edges on both sides,
or contains a triangular ear. -/
theorem boundary_decomposition [Finite V] (out : Outerplanar H) (hc : TwoConnected H) :
    (∃ n : ℕ, 3 ≤ n ∧ ∃ p : V ≃ Fin n,
      ∀ u v, H.Adj u v ↔ Rim (p u) (p v)) ∨
      Nonempty (EdgeSeparator H) ∨ Nonempty (TriangleEar H) := by
  classical
  obtain ⟨p, nc⟩ := full_chart_of_outerplanar out
  have h3 : 3 ≤ Nat.card V := hc.1
  by_cases noChord : ∀ ⦃u v⦄, H.Adj u v → Rim (p u) (p v)
  · refine Or.inl ⟨Nat.card V, h3, p, fun u v => ⟨fun uv => noChord uv, ?_⟩⟩
    intro rim
    cases rim with
    | inl edge =>
      simpa only [← edge, Equiv.symm_apply_apply] using
        ring_edges_of_noncrossing p nc hc (p u)
    | inr edge =>
      simpa only [← edge, Equiv.symm_apply_apply] using
        (ring_edges_of_noncrossing p nc hc (p v)).symm
  · push Not at noChord
    obtain ⟨u, v, uv, nr⟩ := noChord
    exact Or.inr (chord_cases p nc hc uv nr)

end OuterplanarStrong.Support
