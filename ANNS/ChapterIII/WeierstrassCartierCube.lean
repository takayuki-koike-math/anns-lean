module

public import ANNS.ChapterIII.WeierstrassCartierPoint

/-! # ANNS v1.2 p.516. The Cartier divisor of the first coordinate -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 6400
set_option maxHeartbeats 2100000
set_option synthInstance.maxHeartbeats 260000

open CategoryTheory TopologicalSpace Opposite Set Filter
open scoped Topology Classical
namespace ANNS.ChapterIII.ComplexGeometry.WeierstrassPlane

open AlgebraicGeometry ANNS.ChapterII ANNS.ChapterII.Ringed ComplexTangent
open ANNS.Projective HolBundle ProjectiveAtlas ProjectiveMetric ProjectiveMetric.QuotientLine
open AnalyticGeometry AnalyticGeometry.CurveIndex
open QuotientCoherence (germAt)
open scoped PeriodPair LinearAlgebra.Projectivization

variable (L : PeriodPair)


attribute [local instance] compactTorus connectedTorus hausdorffTorus
open LocalEquation Fractions Principal Along
open scoped nonZeroDivisors

abbrev divisorOne := pointDivisor (smooth L) (curveDim L) (0 : Torus L)
abbrev divisorThree := divisorOne L ^ 3

theorem origin_regular (x : Torus L) :
    originEq L x ∈ (LocalRing (surface L) x)⁰ :=
  Cartier.regular_of_ne (smooth L) (equation_ne (smooth L) (origin L)) x

theorem entry_assoc (p : patchAt L 2) :
    Associated (germAt (surface L) p.property (firstEntry L)) (originEq L p.val ^ 3) := by
  obtain ⟨x,hx⟩ := p
  by_cases h : x = 0
  · subst x
    exact firstEntry_order L
  exact (associated_one_iff_isUnit.mpr ((entry_unit L ⟨x,hx⟩).mpr h)).trans
    (associated_one_iff_isUnit.mpr ((origin_unit L h).pow 3)).symm

theorem entry_regular : LocalEquation.Regular (surface L) (firstEntry L) := by
  apply (regular_iff (smooth L)).mpr
  intro p hn
  obtain ⟨u,hu⟩ := entry_assoc L p
  apply nonZeroDivisors.ne_zero (pow_mem (origin_regular L p.val) 3)
  exact hu.symm.trans ((congrArg (· * u.val) hn).trans (zero_mul _))

theorem divisorThree_value (x : Torus L) :
    Cartier.value (surface L) x (divisorThree L) = Cartier.positive (pow_mem (origin_regular L x) 3) := by
  rw [divisorThree,map_pow]
  change Cartier.positive (origin_regular L x) ^ 3 = _
  rw [Cartier.positive,Cartier.positive,← map_pow]
  apply congrArg
  exact Units.ext ((map_pow (embed _) (originEq L x) 3).symm)

theorem defines_near :
    Cartier.Defines (divisorThree L) (liftUnit (entry_regular L)) := by
  apply Cartier.defines_iff.mpr
  intro p
  rw [divisorThree_value]
  change Cartier.cl _ (atUnit (surface L) p (liftUnit _)) = _
  rw [at_lift]
  exact (Cartier.same_positive _ _).mpr (entry_assoc L p)

theorem defines_away :
    Cartier.Defines (divisorThree L) (1 : (M (surface L) (patchAt L 0))ˣ) := by
  apply Cartier.defines_iff.mpr
  intro p
  rw [map_one,divisorThree_value]
  have hp := (finite_patch L p.val).mp p.property
  exact (Cartier.trivial_iff.mpr (by
    obtain ⟨u,hu⟩ := (origin_unit L hp).pow 3
    exact ⟨u,Units.ext (congrArg (embed _) hu)⟩)).symm

end ANNS.ChapterIII.ComplexGeometry.WeierstrassPlane
