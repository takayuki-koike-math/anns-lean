module

public import Oka.CutAxes

/-! A family of topologies for a complex. Coordinate division is only required for individual terms, with no hypothesis on cycles of cones. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Cut
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Stein AnalyticSheaf Transfer Summation
variable {Y : Type} [TopologicalSpace Y] {A : Functions Y} {sm : Montel.Smooth A}
variable {U V W T : Opens Y} {p : Y} {I J : Type}
variable {C D : Tower A.R} {r : Restriction C D}
variable {O : Opens Y} {basis : Tests O} {m n : ℕ}
variable {P : Columns (C.X (n+1)) U J} {i : V ≤ U} {k : W ≤ V}


structure Fields (sm : Montel.Smooth A) (C : Tower A.R) where
  atOpen : ∀ n V, Profile sm V (Sec (C.X n) V)
  diff : ∀ n V, (atOpen n V).S.cont (atOpen (n+1) V).S (action (C.d n) V)
  res : ∀ n {V W : Opens Y} (k : W ≤ V),
    (atOpen n V).S.cont (atOpen n W).S (rest (C.X n) k)

variable (H : Scalars sm) (F : Fields sm C)
variable {s : Coeff A.R V}

/-- A single parameter may cut one of the coordinates of a polydisc. -/
structure Edge (H : Scalars sm) (F : Fields sm C) (s : Coeff A.R V) (k : W ≤ V) : Prop where
  unit : UnitBound A (ρ A.R k s)
  base : Graph (H.R V).S (H.R W).S (coeffAxis s k)
  terms : ∀ n, Graph (F.atOpen n V).S (F.atOpen n W).S (termAxis (C.X n) s k)

abbrev Box (n : ℕ) (I : Type) [Fintype I] (V : Opens Y) :=
  augment H (F.atOpen n V) I

abbrev Zone [Fintype J] (P : Columns (C.X (n+1)) U J) (i : V ≤ U) :=
  zProfile H (F.atOpen n V) (F.atOpen (n+1) V) (F.diff n V) P i

def Parameter (P : Columns (C.X (n+1)) U J) (i : V ≤ U) (s : Coeff A.R V) (k : W ≤ V) :=
  ∀ y : ℕ → Pair (A := A) (C.X n) P.I W, (Box H F n P.I W).S.zero y →
    (∀ j, delta (C.d n) P (k.trans i) (y j) = 0) → ∃ x,
      (Box H F n P.I V).S.rapid x ∧
      Eval (Box H F n P.I W).S (pairAxis (C.X n) P.I s k) x y ∧
      ∀ p, delta (C.d n) P i (x p) = 0

variable {F H}

theorem Edge.graph (e : Edge H F s k) (n : ℕ) (I : Type) [Fintype I] :
    Graph (Box H F n I V).S (Box H F n I W).S (pairAxis (C.X n) I s k) :=
  graph_pair _ _ (e.terms n) e.base

theorem Edge.exact [Fintype J] (e : Edge H F s k) (hV : basis.good V)
    {P : Columns (C.X (n+2)) U J} {T : Opens Y} {Q : Columns (C.X (n+1)) T P.I}
    {j : T ≤ U} (L : Frames basis.good (C.d n) (C.d (n+1)) P j Q)
    (i : V ≤ T) : Parameter H F Q i s k := by
  intro y hy he
  exact graph_kernel
    (delta_arrow (P := Q) (i := i) H _ _ (F.diff n V))
    (delta_arrow (P := P) (i := i.trans j) H _ _ (F.diff (n+1) V))
    (e.graph n Q.I) (e.graph (n+1) P.I) (e.graph (n+2) J).injective
    (cont_delta H _ _ (F.diff n W) Q (k.trans i))
    (delta_term (d := C.d n) (P := Q) (s := s) (k := k) (i := i))
    (delta_sq (C.sq n) L i) (delta_onto L i hV) hy he

/-- The final row index of every tail is finite, even though it is passed
to the induction as an arbitrary type. -/
theorem tailFinite (h : Tail r basis m n P) : Nonempty (Fintype J) := by
  cases h with
  | start => exact ⟨inferInstance⟩
  | step _ _ _ _ _ => exact ⟨inferInstance⟩

theorem Edge.parameter (e : Edge H F s k) (hV : basis.good V)
    (top : ∀ V, ∀ x : Sec (C.X (m+1)) V, x = 0)
    (tail : Tail r basis m n P) (i : V ≤ U) : Parameter H F P i s k := by
  cases tail with
  | start =>
    intro y hy _
    apply graph_top (f := (delta (C.d m) (initial _ U) i).toAddMonoidHom)
      (e.graph _ _) hy
    intro x
    apply (delta_zero x).mpr
    constructor
    · rw [top V (action _ _ _),top V (lin _ _ _)]
    · exact funext fun z => z.elim
  | step prev j Q big _ =>
    obtain ⟨fJ⟩ := tailFinite prev
    exact e.exact hV big i

theorem Edge.cycles [Fintype J] (e : Edge H F s k) (hV : basis.good V)
    (top : ∀ V, ∀ x : Sec (C.X (m+1)) V, x = 0)
    (tail : Tail r basis m n P) (i : V ≤ U) (y : ℕ → Z (C.d n) P (k.trans i))
    (hy : (Zone H F P (k.trans i)).S.zero y) :
    ∃ x, (Zone H F P i).S.rapid x ∧
      Eval (Zone H F P (k.trans i)).S (zAxis (C.d n) P i s k) x y :=
  graph_sub H _ _ (F.diff n V) _ _ (F.diff n W) (e.parameter hV top tail i) y hy

end Oka.Grauert.Cut
