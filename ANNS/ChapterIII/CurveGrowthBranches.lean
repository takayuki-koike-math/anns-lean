module

public import ANNS.ChapterIII.CurveGrowthFull

/-! # ANNS III.2.71–72. A fixed finite module of all germs over one fibre -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 246000

namespace ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.CurveBlowup

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite AlgebraicGeometry
open ANNS.ChapterII ANNS.ChapterII.Ringed LocRingSpC Filter Set
open scoped Topology Classical
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 7400
open ANNS.ChapterIII.ComplexTangent
open Modification Cartier Cartier.Pullback IdentityGluing
open Dimension Reduction LocalCoordinates IsLocalRing
open Atlas.Ramification (FiniteMap)
open scoped ENat
attribute [local instance] OpenLift.incl_open
variable {R T S L N : LocRingSpC} {n m d : ℕ} {x : R.space} {y : T.space} {z : S.space}
    {π : T ⟶ R} {q : S ⟶ T} {f : N ⟶ R} {u : N ⟶ T} {v : N ⟶ S}
    {A W E K : Set R.space}

open Oka.Transfer (Fiber)

abbrev Branch (f : N ⟶ R) (x : R.space) (p : Fiber (FiniteDimension.base f) x) :=
  LocalRing N p.val

/-- The local action is attached to the particular finite map, even when the
underlying ring also carries actions through other morphisms. -/
@[instance_reducible] def action (f : N ⟶ R) (x : R.space) (p : Fiber (FiniteDimension.base f) x) :
    Algebra (LocalRing R x) (Branch f x p) :=
  (FiniteDimension.stalk f p.val p.property).toAlgebra

attribute [local instance] action

abbrev Germs (f : N ⟶ R) (x : R.space) :=
  ∀ p : Fiber (FiniteDimension.base f) x, Branch f x p

abbrev Bounds (f : N ⟶ R) (x : R.space) :=
  Submodule (LocalRing R x) (Germs f x)

theorem stalk_finite (h : IsComplexSpace R) (k : IsComplexSpace N) (hf : FiniteMap f)
    (p : N.space) (hp : f.val.base p = x) : (FiniteDimension.stalk f p hp).Finite := by
  subst x
  exact FiniteDimension.finite_local f k h hf p

theorem finite (h : IsComplexSpace R) (k : IsComplexSpace N) (hf : FiniteMap f)
    (x : R.space) : Module.Finite (LocalRing R x) (Germs f x) := by
  let _ := ((FiniteDimension.finite_over f hf).finite x).fintype
  let _ : ∀ p : Fiber (FiniteDimension.base f) x, Module.Finite (LocalRing R x) (Branch f x p) :=
    fun p => stalk_finite h k hf p.val p.property
  exact Module.Finite.pi

theorem acc (h : IsComplexSpace R) (k : IsComplexSpace N) (hf : FiniteMap f)
    (x : R.space) : WellFounded ((· > ·) : Bounds f x → Bounds f x → Prop) := by
  let _ := h.noetherian x
  let _ := finite h k hf x
  exact (_root_.IsNoetherian.wf (R := LocalRing R x) (M := Germs f x) inferInstance)

theorem scalar (e : u ≫ π = f) (p : N.space) (hp : f.val.base p = x)
    (hq : π.val.base (u.val.base p) = x) (a : LocalRing R x) :
    Pullback.sharp u p (FiniteDimension.stalk π _ hq a) = FiniteDimension.stalk f p hp a := by
  subst f x
  exact DFunLike.congr_fun (sharp_comp u π p).symm a

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.CurveBlowup
