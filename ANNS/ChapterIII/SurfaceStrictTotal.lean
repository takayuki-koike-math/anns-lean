module

public import ANNS.ChapterIII.SurfaceStrictDifference

/-! # ANNS III.2.71–72. The reduced ideal of an inverse image from the local Nullstellensatz -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 850000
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

theorem preimage_ideal (h : IsComplexSpace R) (g : IsComplexSpace T) (hw : AnalyticSubset R W)
    (π : T ⟶ R) (y : T.space) :
    (vanishing T (π.val.base ⁻¹' W)).atPoint y =
      (Ideal.map (sharp π y) ((vanishing R W).atPoint (π.val.base y))).radical := by
  have he := sheaf_stalk g _ (extend_finite π (finite_vanishing h hw)) y
  rwa [extend_support,support_vanishing hw,extended_stalk] at he

theorem preimage_eq (h : IsComplexSpace R) (g : IsComplexSpace T) (hw : AnalyticSubset R W)
    {a : LocalRing R (π.val.base y)}
    (ha : (vanishing R W).atPoint (π.val.base y) = Ideal.span {a})
    {b : LocalRing T y} (hb : sharp π y a = b) :
    (vanishing T (π.val.base ⁻¹' W)).atPoint y = (Ideal.span {b}).radical := by
  rw [preimage_ideal h g hw,ha,Ideal.map_span,image_singleton,hb]

variable {a : LocalRing R (π.val.base y)} {u v : LocalRing T y}

theorem Transform.total (t : Transform π y a u v m) (h : IsComplexSpace R)
    (g : IsComplexSpace T) (hw : AnalyticSubset R W)
    (ha : (vanishing R W).atPoint (π.val.base y) = Ideal.span {a}) :
    (vanishing T (π.val.base ⁻¹' W)).atPoint y = Ideal.span {u} ⊓ Ideal.span {v} := by
  rw [preimage_eq h g hw ha t.factor,← Ideal.span_singleton_mul_span_singleton,
    ← Ideal.span_singleton_pow,Ideal.radical_mul,Ideal.radical_pow _ (Nat.succ_ne_zero _),
    ((Ideal.span_singleton_prime t.exceptional.ne_zero).mpr t.exceptional).isRadical.radical,
    t.reduced.radical]

theorem Transform.strict_ideal (t : Transform π y a u v m) (h : IsComplexSpace R)
    (g : IsComplexManifold T) (hw : AnalyticSubset R W) (he : AnalyticSubset R E)
    (ha : (vanishing R W).atPoint (π.val.base y) = Ideal.span {a})
    (hu : (vanishing T (π.val.base ⁻¹' E)).atPoint y = Ideal.span {u}) :
    (vanishing T (strict π E W)).atPoint y = Ideal.span {v} := by
  have := ((corollary_2_5 g).2 y).2.1
  rw [Modification.strict,Set.preimage_sdiff]
  exact difference_ideal (R := T) (x := y) (s := u) (w := v)
    (W := π.val.base ⁻¹' W) (E := π.val.base ⁻¹' E) (example_2_31_i g) (analytic_preimage hw π) (analytic_preimage he π)
    hu t.exceptional t.proper t.reduced (t.total h (example_2_31_i g) hw ha)

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.SurfaceDescent.Curve
