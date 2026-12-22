module

public import ANNS.ChapterIII.PlaneCurvePositive
public import ANNS.ChapterIII.PicardRealParts
public import ANNS.ChapterIII.ProjectiveHodgeNumbers

/-! # ANNS Exercise III.3. Scalar compatibility in degree two and the one-dimensional complex coefficient space -/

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

abbrev Coeff (X : TopCat.{0}) := (LocalDeRham.H X 2).obj (LocalDeRham.constants X)
abbrev scale (r : ℂ) := (AddMonoidHom.mulLeft r).toIntLinearMap

theorem coeff_smul (r : ℂ) (z : Coeff X) :
    constantCohomology X 2 (r • z) =
      Sheaf.H.map (coefficient X (scale r)) 2 (constantCohomology X 2 z) := by
  let M := LocalDeRham.constants X
  let u := (LocalDeRham.constantIso X).hom
  let t := LocalDeRham.scalars X r
  have he : mult M t ≫ u = u ≫ coefficient X (scale r) := by
    ext V a
    apply Subtype.ext
    funext y
    rfl
  let w : (Underlying.D (LocalDeRham.Coeff X) 2).obj M := z
  change Sheaf.H.map u 2 (Underlying.compare M 2 (t • w)) =
    Sheaf.H.map (coefficient X (scale r)) 2 (Sheaf.H.map u 2 (Underlying.compare M 2 w))
  rw [CartanSerre.compare_smul,← Sheaf.H.map_comp_apply,he,Sheaf.H.map_comp_apply]

def pullCoeff {Y : TopCat.{0}} (g : Y ⟶ X) : Coeff X →ₗ[ℂ] Coeff Y where
  toFun z := (constantCohomology Y 2).symm (pullConstant g ℂ 2 (constantCohomology X 2 z))
  map_add' z w := by rw [map_add,map_add,map_add]
  map_smul' r z := by
    apply (constantCohomology Y 2).injective
    simp only [RingHom.id_apply,coeff_smul,AddEquiv.apply_symm_apply,pullConstant_coeff]

theorem coeff_dimension : Module.finrank ℂ (Coeff ambient) = 1 := by
  let g := DeRham.fs 2
  let e := ((LocalDeRham.H ambient 2).mapIso (DeRham.frameConstants g)).toLinearEquiv.trans
    (DeRham.sheafComparison (IsUnitaryFlat.trivial (standard 2) 1) (pureStd 2) 2)
  refine e.finrank_eq.trans ((DeRham.betti_eq g 2).trans ?_)
  rw [DeRham.projective_betti,ite_eq_left (by exact ⟨⟨1,rfl⟩,by decide⟩)]

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.PlaneCurve
