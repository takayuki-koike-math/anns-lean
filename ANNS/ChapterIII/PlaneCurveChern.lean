module

public import ANNS.ChapterIII.PlaneCurveCoefficients
public import ANNS.ChapterIII.CurveIntegralClass

/-! # ANNS Exercise III.3. Complexifying the first Chern class commutes with restriction -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 250000

open Set Filter Function TopologicalSpace
open scoped Topology Classical ContDiff
namespace ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.PlaneCurve

open CategoryTheory CategoryTheory.Limits Opposite
open AlgebraicGeometry ANNS.ChapterII ANNS.ChapterII.Ringed ComplexTangent
open ANNS.Projective ProjectiveAtlas ProjectiveMetric HolBundle
open scoped LinearAlgebra.Projectivization Manifold
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 6200

open ANNS.ChapterII.SheafModules OrderedCech OrderedCech.Comparison Descent
open HolBundle.Line
attribute [local instance] OrderedCech.has_ext
variable {X : TopCat.{0}} {A : Atlas X} {ι : Type} {W : ι → Opens X}

open QuotientCoherence (germAt)
open LocalEquation Fractions Principal Along LocRingSpC
attribute [local instance] PlaneCurve.countable PlaneCurve.connects
variable {d : ℕ} {i j : Ind} {x : Plane} {T : Opens Plane}

open Integration CurveIndex Intersection Weil

open OrderedCech.TopologicalComparison Comparison.BaseMap
open HolBundle.Presentation HolBundle.Presentation.Hodge
open LocalDeRham (constantCohomology constantIso scalars)
open Oka.Grauert.Serre (mult)

abbrev includeInt := (Int.castAddHom ℂ).toIntLinearMap

def c1C {S : LocRingSpC} (h : IsComplexManifold S) :
    Picard.Classes S →+ Coeff S.space.toTopCat :=
  (constantCohomology S.space.toTopCat 2).symm.toAddMonoidHom.comp
    ((Sheaf.H.map (coefficient S.space.toTopCat includeInt) 2).comp (Picard.c1 (example_2_31_i h)))

theorem c1C_eq {S : LocRingSpC} (h : IsComplexManifold S) (L : Picard.Classes S) :
    constantCohomology S.space.toTopCat 2 (c1C h L) =
      Sheaf.H.map (coefficient S.space.toTopCat includeInt) 2 (Picard.c1 (example_2_31_i h) L) :=
  AddEquiv.apply_symm_apply _ _

theorem pull_c1C {S U : LocRingSpC} (h : IsComplexManifold S) (k : IsComplexManifold U)
    (g : U ⟶ S) (L : Picard.Classes S) :
    pullCoeff g.val.base (c1C h L) = c1C k (restrictLine g L) := by
  let := h.hausdorff
  let := k.hausdorff
  let := h.countable
  let := k.countable
  let := remark_2_30 (example_2_31_i h)
  let := remark_2_30 (example_2_31_i k)
  apply (constantCohomology U.space.toTopCat 2).injective
  rw [c1C_eq k,restrict_chern (example_2_31_i h) (example_2_31_i k)]
  refine (AddEquiv.apply_symm_apply _ _).trans ?_
  let b := pullConstant (X:=S.space.toTopCat) (Y:=U.space.toTopCat) g.val.base ℂ 2
  exact (congrArg b (c1C_eq h L)).trans (pullConstant_coeff g.val.base includeInt _)

theorem re_coeff (X : TopCat.{0}) :
    coefficient X includeInt ≫ coefficient X Complex.reAddGroupHom.toIntLinearMap =
      integersReal X := by
  ext V a
  apply Subtype.ext
  funext y
  exact Complex.intCast_re (a.val y)

theorem real_zero {S : LocRingSpC} (h : IsComplexManifold S) (L : Picard.Classes S)
    (hz : c1C h L = 0) :
    Sheaf.H.map (integersReal S.space.toTopCat) 2 (Picard.c1 (example_2_31_i h) L) = 0 := by
  rw [← re_coeff,Sheaf.H.map_comp_apply,← c1C_eq h,hz,map_zero,map_zero]

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.PlaneCurve
