module

public import ANNS.ChapterIII.SurfaceStrictTotal

/-! # ANNS III.2.71–72. Defining equations and their intrinsic numerical bounds -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 246000

namespace ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.SurfaceDescent.Curve

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite AlgebraicGeometry
open ANNS.ChapterII ANNS.ChapterII.Ringed LocRingSpC Filter Set
open scoped Topology Classical
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 7400
variable {R T S L : LocRingSpC}
open Modification Cartier Cartier.Pullback LocalEquation Crossings Components
open IdentityGluing.OpenRestriction PointPrincipal
open scoped ENat
attribute [local instance] OpenLift.incl_open
variable {π : T ⟶ R} {ρ : S ⟶ T} {i : T ⟶ R}
    {W Z E G : Set R.space} {A : Set T.space} {x : R.space} {y : T.space}
    {n m k : ℕ} {I : DefiningIdeal R}
open PointBlowup ANNS.ChapterIII.ComplexTangent
open Atlas.ChartModel
variable {X : Type} [TopologicalSpace X] {M : Atlas X} {p : X}
    {B C : Set X}
open IsLocalRing LocalCoordinates
open Branches
variable {s w : LocalRing R x} {Q P : SetGerm R x}

structure Equation (R : LocRingSpC) (W : Set R.space) (x : R.space)
    (a : LocalRing R x) : Prop where
  nz : a ≠ 0
  ideal : (vanishing R W).atPoint x = Ideal.span {a}

def TBound (R : LocRingSpC) (W : Set R.space) (x : R.space) (n : ℕ) : Prop :=
  ∃ a, Equation R W x a ∧ Order.coheight (tj R x a) ≤ (n : ℕ∞)

def LinearAt (R : LocRingSpC) (W : Set R.space) (x : R.space) : Prop :=
  ∃ a, Equation R W x a ∧ a ∉ maximalIdeal (LocalRing R x) ^ 2

theorem of_hypersurface (hw : Codimension.Hypersurface R W) (x : R.space) :
    ∃ a, Equation R W x a := by
  obtain ⟨b,hb,e⟩ := Branches.principal hw x
  exact ⟨b,hb,e⟩

variable {a b : LocalRing R x}

theorem Equation.reduced (q : Equation R W x a) : (Ideal.span {a}).IsRadical := by
  rw [← q.ideal]
  exact vanishing_radical _ _ _

theorem Equation.zero_iff (q : Equation R W x a) (hw : AnalyticSubset R W) :
    x ∈ W ↔ a ∈ maximalIdeal (LocalRing R x) := by
  have ht : x ∈ W ↔ (vanishing R W).atPoint x ≠ ⊤ :=
    (show x ∈ W ↔ x ∈ (vanishing R W).support by rw [support_vanishing hw])
  rw [ht,q.ideal]
  exact ⟨fun he => le_maximalIdeal he (Ideal.mem_span_singleton_self _),
    Ideal.span_singleton_ne_top⟩

theorem Equation.jac_eq (q : Equation R W x a) (p : Equation R W x b) :
    tj R x a = tj R x b := by
  have he := q.ideal.symm.trans p.ideal
  exact le_antisymm (jac_mono (Ideal.mem_span_singleton.mp
    (he.le (Ideal.mem_span_singleton_self _)))) (jac_mono (Ideal.mem_span_singleton.mp
    (he.ge (Ideal.mem_span_singleton_self _))))

theorem Equation.bound (q : Equation R W x a) (h : IsComplexManifold R)
    (hx : ModeledAt R x 2) : ∃ n, TBound R W x n := by
  have := ((corollary_2_5 h).2 x).1
  have hf := finite_colength (tj_isolated h hx q.nz q.reduced)
  exact ⟨_,a,q,(ENat.natCast_toNat hf.ne).ge⟩

theorem TBound.mono (b : TBound R W x n) (h : n ≤ m) : TBound R W x m := by
  obtain ⟨a,q,hb⟩ := b
  exact ⟨a,q,hb.trans (Nat.cast_le.mpr h)⟩

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.SurfaceDescent.Curve
