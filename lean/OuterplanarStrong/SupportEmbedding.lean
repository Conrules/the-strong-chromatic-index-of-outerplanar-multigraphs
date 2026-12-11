import Mathlib.Data.Set.Card
import Mathlib.Data.Finset.Sort
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected

namespace OuterplanarStrong.Support

/-!
Circular placements and two-connected boundaries. The chart proofs are adapted from
the workspace's LiLiLiu formalization, files Basic.lean and OuterplaneChart.lean.
-/

/-- Strict alternation of edge endpoints in a linear chart of a circular order. -/
def Crosses (a b c d : ℕ) : Prop :=
  min a b < min c d ∧ min c d < max a b ∧ max a b < max c d ∨
  min c d < min a b ∧ min a b < max c d ∧ max c d < max a b

/-- Outerplanarity via an injective placement in a cyclic order with noncrossing chords. -/
def Outerplanar {V : Type*} (G : SimpleGraph V) : Prop :=
  ∃ n : ℕ, ∃ p : V ↪ Fin n, ∀ ⦃u v x y⦄, G.Adj u v → G.Adj x y →
    ¬ Crosses (p u).val (p v).val (p x).val (p y).val

/-- A two-connected graph has at least three vertices and remains connected after
deleting any one vertex. -/
def TwoConnected {V : Type*} (G : SimpleGraph V) : Prop :=
  3 ≤ Nat.card V ∧ G.Connected ∧ ∀ v : V, (G.induce ({v}ᶜ : Set V)).Connected

/-- A fixed placement remains valid after deleting edges. -/
theorem Outerplanar.mono {V : Type*} {G H : SimpleGraph V} (hGH : G ≤ H)
    (hH : Outerplanar H) : Outerplanar G := by
  obtain ⟨n, p, nc⟩ := hH
  exact ⟨n, p, fun _ _ _ _ e f => nc (hGH e) (hGH f)⟩

/-- Restrict the chart to the vertices of an induced subgraph. -/
theorem Outerplanar.induce {V : Type*} {G : SimpleGraph V} (out : Outerplanar G) (S : Set V) :
    Outerplanar (G.induce S) := by
  obtain ⟨m, p, nc⟩ := out
  exact ⟨m, (Function.Embedding.subtype _).trans p, fun _ _ _ _ hu hv => nc hu hv⟩

variable {V : Type*} {G : SimpleGraph V}

def Noncrossing {n : Nat} (G : SimpleGraph V) (p : V → Fin n) : Prop :=
  ∀ ⦃u v x y⦄, G.Adj u v → G.Adj x y →
    ¬ Crosses (p u).val (p v).val (p x).val (p y).val

private def cyclicBetween (a b c : Nat) : Prop :=
  (a < b ∧ b < c) ∨ (b < c ∧ c < a) ∨ (c < a ∧ a < b)

private theorem crosses_iff_cyclic (a b c d : Nat) :
    Crosses a b c d ↔
      (cyclicBetween a c b ∧ cyclicBetween b d a) ∨
      (cyclicBetween a d b ∧ cyclicBetween b c a) := by
  unfold Crosses cyclicBetween
  by_cases ab : a ≤ b <;> by_cases cd : c ≤ d <;>
    simp only [Nat.min_def,Nat.max_def,ab,cd,if_true,if_false] <;> omega

private theorem crosses_orderEmbedding {n m : Nat} (f : Fin n ↪o Fin m)
    (a b c d : Fin n) :
    Crosses (f a).val (f b).val (f c).val (f d).val ↔
      Crosses a.val b.val c.val d.val := by
  have read (i j : Fin n) : (f i).val < (f j).val ↔ i.val < j.val := f.lt_iff_lt
  simp only [crosses_iff_cyclic,cyclicBetween,read]

/-- Discard empty positions from the circular chart while preserving crossing. -/
theorem full_chart_of_outerplanar [Finite V] (out : Outerplanar G) :
    ∃ e : V ≃ Fin (Nat.card V), Noncrossing G e := by
  classical
  obtain ⟨m,p,nc⟩ := out
  let S := Set.range p
  let q : V ≃ S := Equiv.ofInjective p p.injective
  let _ : Fintype S := Fintype.ofFinite S
  have count : Fintype.card S = Nat.card V := by
    rw [← Nat.card_eq_fintype_card]
    exact Nat.card_congr q.symm
  let arrange := Fintype.orderIsoFinOfCardEq S count
  let e : V ≃ Fin (Nat.card V) := q.trans arrange.symm.toEquiv
  let incl : S ↪o Fin m := { toFun := Subtype.val, inj' := Subtype.val_injective, map_rel_iff' := Iff.rfl }
  let display := arrange.toOrderEmbedding.trans incl
  have read (v : V) : display (e v) = p v := by
    change (arrange (arrange.symm (q v))).val = p v
    rw [arrange.apply_symm_apply]
    rfl
  refine ⟨e, ?_⟩
  intro u v x y hu hx crossing
  have old := (crosses_orderEmbedding display (e u) (e v) (e x) (e y)).mpr crossing
  rw [read,read,read,read] at old
  exact nc hu hx old

def rotateNat (n k x : Nat) : Nat := if x < k then x + (n - k) else x-k

private theorem cyclicBetween_rotate {n k a b c : Nat} (kn : k ≤ n)
    (ha : a < n) (hb : b < n) (hc : c < n) :
    cyclicBetween (rotateNat n k a) (rotateNat n k b) (rotateNat n k c) ↔ cyclicBetween a b c := by
  unfold cyclicBetween rotateNat
  by_cases ak : a < k <;> by_cases bk : b < k <;> by_cases ck : c < k <;>
    simp only [ak,bk,ck,if_true,if_false] <;> omega

theorem crosses_rotate {n k a b c d : Nat} (kn : k ≤ n)
    (ha : a < n) (hb : b < n) (hc : c < n) (hd : d < n) :
    Crosses (rotateNat n k a) (rotateNat n k b) (rotateNat n k c) (rotateNat n k d) ↔
      Crosses a b c d := by
  simp only [crosses_iff_cyclic, cyclicBetween_rotate kn ha hc hb, cyclicBetween_rotate kn hb hd ha,
    cyclicBetween_rotate kn ha hd hb, cyclicBetween_rotate kn hb hc ha]

def rotateChart (n k : Nat) (kn : k ≤ n) : Fin n ↪ Fin n where
  toFun x := ⟨rotateNat n k x.val, by
    have hx := x.isLt
    unfold rotateNat
    split <;> omega⟩
  inj' := by
    intro x y eq
    apply Fin.ext
    have hx := x.isLt
    have hy := y.isLt
    have he := congrArg Fin.val eq
    change rotateNat n k x.val = rotateNat n k y.val at he
    unfold rotateNat at he
    by_cases ax : x.val < k <;> by_cases ay : y.val < k <;>
      simp only [ax,ay,if_true,if_false] at he <;> omega

/-- The cut shift is a bijection on the full circular chart. -/
noncomputable def rotateEquiv (n k : Nat) (kn : k ≤ n) : Fin n ≃ Fin n :=
  Equiv.ofBijective (rotateChart n k kn)
    ((Fintype.bijective_iff_injective_and_card _).mpr ⟨(rotateChart n k kn).injective,rfl⟩)

theorem Noncrossing.rotate {n : Nat} {p : V → Fin n} (nc : Noncrossing G p)
    (k : Nat) (kn : k ≤ n) : Noncrossing G (rotateChart n k kn ∘ p) := by
  intro u v x y hu hv cross
  apply nc hu hv
  exact (crosses_rotate kn (p u).isLt (p v).isLt (p x).isLt (p y).isLt).mp cross

private theorem reach_stays_below {X : Type*} {H : SimpleGraph X} {p : X → Nat} {j : Nat}
    (stays : ∀ ⦃u v⦄, p u < j → H.Adj u v → p v < j)
    {u v : X} (walk : H.Walk u v) (lo : p u < j) : p v < j := by
  induction walk with
  | nil => exact lo
  | cons adj _ ih => exact ih (stays lo adj)

/-- In any cut of the circular order, the first and last occupied positions
are adjacent in a two-connected noncrossing graph. -/
theorem extremes_adj [Finite V] {n : Nat} (p : V ↪ Fin n) (nc : Noncrossing G p)
    (conn : TwoConnected G) {a b : V} (ab : a ≠ b)
    (first : ∀ v, (p a).val ≤ (p v).val) (last : ∀ v, (p v).val ≤ (p b).val) :
    G.Adj a b := by
  classical
  let _ : Nontrivial V := ⟨a,b,ab⟩
  let _ : Fintype (G.neighborSet a) := Fintype.ofFinite _
  let A := (G.neighborSet a).toFinset
  let N := A.image (fun v => (p v).val)
  obtain ⟨v,hv⟩ := conn.2.1.preconnected.exists_adj_of_nontrivial a
  have some : N.Nonempty := ⟨(p v).val, Finset.mem_image.mpr ⟨v, by simpa [A] using hv, rfl⟩⟩
  obtain ⟨j,jIn,jMax⟩ := Finset.mem_image.mp (Finset.max'_mem N some)
  have aj : G.Adj a j := by simpa [A] using jIn
  by_cases jb : j = b
  · exact jb ▸ aj
  have bound (v : V) (hv : G.Adj a v) : (p v).val ≤ (p j).val := by
    rw [jMax]
    exact Finset.le_max' N _ (Finset.mem_image.mpr ⟨v, by simpa [A] using hv, rfl⟩)
  have strict {u v : V} (le : (p u).val ≤ (p v).val) (ne : u ≠ v) :
      (p u).val < (p v).val :=
    lt_of_le_of_ne le (fun eq => ne (p.injective (Fin.ext eq)))
  have lowA : (p a).val < (p j).val := strict (first j) (G.ne_of_adj aj)
  have highB : (p j).val < (p b).val := strict (last j) jb
  let D : Set V := ({j} : Set V)ᶜ
  have stays {u v : D} (lo : (p u.val).val < (p j).val) (adj : (G.induce D).Adj u v) :
      (p v.val).val < (p j).val := by
    by_contra notLow
    have high : (p j).val < (p v.val).val :=
      strict (Nat.le_of_not_gt notLow) (fun e => v.property e.symm)
    have edge : G.Adj u.val v.val := adj
    by_cases ea : u.val = a
    · exact (not_lt_of_ge (bound _ (ea ▸ edge))) high
    have Au : (p a).val < (p u.val).val := strict (first u.val) (fun e => ea e.symm)
    have uv : (p u.val).val < (p v.val).val := lo.trans high
    have cross : Crosses (p a).val (p j).val (p u.val).val (p v.val).val := by
      rw [Crosses, min_eq_left lowA.le, max_eq_right lowA.le, min_eq_left uv.le, max_eq_right uv.le]
      exact Or.inl ⟨Au,lo,high⟩
    exact nc aj edge cross
  let aD : D := ⟨a,G.ne_of_adj aj⟩
  let bD : D := ⟨b,fun eq => jb eq.symm⟩
  obtain ⟨walk⟩ := (conn.2.2 j).preconnected aD bD
  have lo := reach_stays_below (p := fun x : D => (p x.val).val)
    (fun {_ _} h hAdj => stays h hAdj) walk lowA
  exact False.elim ((not_lt_of_ge highB.le) lo)

/-- The next vertex in a full circular chart. -/
def ringNext {n : Nat} (i : Fin n) : Fin n :=
  if h : i.val+1 < n then ⟨i.val+1,h⟩ else ⟨0, Nat.zero_lt_of_lt i.isLt⟩

/-- A two-connected noncrossing graph contains all consecutive boundary edges. -/
theorem ring_edges_of_noncrossing [Finite V] {n : Nat} (p : V ≃ Fin n) (nc : Noncrossing G p)
    (conn : TwoConnected G) (i : Fin n) : G.Adj (p.symm i) (p.symm (ringNext i)) := by
  have count : Nat.card V = n := (Nat.card_congr p).trans (by simp)
  have big : 3 ≤ n := count ▸ conn.1
  let k := (ringNext i).val
  have kn : k ≤ n := (ringNext i).isLt.le
  let q := p.toEmbedding.trans (rotateChart n k kn)
  have ncQ : Noncrossing G q := nc.rotate k kn
  let a := p.symm (ringNext i)
  let b := p.symm i
  have firstA : (q a).val = 0 := by
    change rotateNat n k (p (p.symm (ringNext i))).val = 0
    rw [p.apply_symm_apply]
    simp [k,rotateNat]
  have lastB : (q b).val + 1 = n := by
    change rotateNat n k (p (p.symm i)).val + 1 = n
    rw [p.apply_symm_apply]
    have bi := i.isLt
    by_cases hi : i.val+1 < n
    · have eq : k = i.val+1 := by simp [k,ringNext,hi]
      rw [eq]
      simp [rotateNat]
      omega
    · have eq : k = 0 := by simp [k,ringNext,hi]
      rw [eq]
      simp [rotateNat]
      omega
  have ab : a ≠ b := by
    intro eq
    have vals := congrArg (fun w => (q w).val) eq
    omega
  have first (v : V) : (q a).val ≤ (q v).val := by omega
  have last (v : V) : (q v).val ≤ (q b).val := by
    have bound := (q v).isLt
    omega
  exact G.adj_symm (extremes_adj q ncQ conn ab first last)

end OuterplanarStrong.Support
