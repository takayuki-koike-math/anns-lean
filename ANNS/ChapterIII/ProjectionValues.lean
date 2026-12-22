module

public import Oka.AnalyticSpaceSteinCompose
public import Oka.EvaluatedSquareValues
public import Oka.EvaluatedSquareLifting
public import Oka.EvaluatedOpenQuotient
public import Oka.EvaluatedSpace
public import Oka.AnalyticSpaceSteinModel

/-! # ANNS III.2.187. Evaluation on a quotient locally given by proper projections -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1370000
set_option synthInstance.maxHeartbeats 220000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
namespace ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.ProjectionCharts

open Set Oka Oka.Grauert Oka.Grauert.AnalyticSpace Oka.Transfer
variable {X Y K : AnalyticSpace} {V : Opens X}
variable {W : Type} [TopologicalSpace W] {p : TopCat.of X ⟶ TopCat.of W}

/-- Every point has a saturated chart whose quotient is already an analytic space.
    The pointwise criterion avoids any advance choice of sheaf on W. -/
def Models (X : AnalyticSpace) {W : Type} [TopologicalSpace W]
    (p : TopCat.of X ⟶ TopCat.of W) : Prop :=
  ∀ x : X, ∃ (V : Opens X) (K : AnalyticSpace) (q : OpenPart.space V ⟶ K),
    x ∈ V ∧ SteinProjection q ∧
    (∀ a : V, ∀ z : X, p a.val = p z → z ∈ V) ∧
    (∀ a b : V, q.base a = q.base b ↔ p a.val = p b.val)

variable (r : Topology.IsQuotientMap p) (m : Models X p)
include r m

theorem constant (P : Opens W) (s : Coeff X.R (pre p P)) (x y : pre p P)
    (b : p x.val = p y.val) : X.evaluations.ev x s = X.evaluations.ev y s := by
  obtain ⟨V,K,q,hx,t,d,e⟩ := m x.val
  let a := OpenPart.inclusion (X := X) V
  obtain ⟨j,_,w,_⟩ := Evaluated.open_quotient (a := a.base) (p := p) (q := q.base)
    (OpenPart.immersion V).embedding r t.quotient
    (fun v z i => ⟨⟨z,d v z i⟩,rfl⟩) e
  obtain ⟨u,l⟩ := (t.sections (pre j P)).surjective
    (pull (Evaluated.square a.lift.σ w) P s)
  have f (z : pre p P) (hz : z.val ∈ V) :
      ∃ h : q.base ⟨z.val,hz⟩ ∈ pre j P, X.evaluations.ev z s =
        K.evaluations.ev ⟨q.base ⟨z.val,hz⟩,h⟩ u := by
    let v : V := ⟨z.val,hz⟩
    have h : q.base v ∈ pre j P := by
      change j (q.base v) ∈ P
      rw [Evaluated.square_point w]
      exact z.property
    refine ⟨h,?_⟩
    let z' : pre q.base (pre j P) := ⟨v,h⟩
    refine Eq.trans ?_ (q.values _ u z')
    rw [l,Evaluated.square_apply,(OpenPart.space V).evaluations.res]
    exact (a.values _ s ⟨v,z.property⟩).symm
  have hy := d ⟨x.val,hx⟩ y.val b
  obtain ⟨_,i⟩ := f x hx
  obtain ⟨_,k⟩ := f y hy
  exact i.trans ((congrArg (fun v : pre j P => K.evaluations.ev v u)
    (Subtype.ext ((e ⟨x.val,hx⟩ ⟨y.val,hy⟩).mpr b))).trans k.symm)

def repr (r : Topology.IsQuotientMap p) {P : Opens W} (z : P) : pre p P :=
  let x := (r.surjective z.val).choose
  ⟨x,show p x ∈ P by rw [(r.surjective z.val).choose_spec]; exact z.property⟩

omit m in
theorem point {P : Opens W} (z : P) : p (repr r z) = z.val :=
  (r.surjective z.val).choose_spec

theorem apply {P : Opens W} (z : pre p P) (s : Coeff X.R (pre p P)) :
    X.evaluations.ev (repr r ⟨p z,z.property⟩) s = X.evaluations.ev z s :=
  constant r m _ s _ z (point r _)

abbrev direct (X : AnalyticSpace) {W : Type} [TopologicalSpace W]
    (p : TopCat.of X ⟶ TopCat.of W) := Evaluated.direct X.R p

/-- Retain the full (possibly nonreduced) structure sheaf. -/
def values (r : Topology.IsQuotientMap p) (m : Models X p) : Evaluated (direct X p) where
  ev z := X.evaluations.ev (repr r z)
  res := by
    intro P Q i z s
    refine (X.evaluations.res (pre_le p i) (repr r z) s).trans ?_
    exact constant r m _ s _ _ ((point r z).trans (point r ⟨z.val,i z.property⟩).symm)
  continuous := by
    intro P s
    apply (r.restrictPreimage_isOpen P.isOpen).continuous_iff.mpr
    let v := fun z : pre p P => X.evaluations.ev (repr r ⟨p z,z.property⟩) s
    have e : v = fun z : pre p P => X.evaluations.ev z s := funext fun z => apply r m z s
    change Continuous v
    rw [e]
    exact X.evaluations.continuous _

theorem first_values :
    Evaluated.Values (f := p) X.evaluations (values r m) (𝟙 (direct X p)) :=
  fun _ s x => (apply r m x s).symm

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.ProjectionCharts
