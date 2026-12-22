module

public import ANNS.ChapterIII.PicardConstantParts
public import ANNS.ChapterIII.CartanSerreScalars
public import ANNS.ChapterII.LocalDRCechScalar

/-! # ANNS III.2.138. Linear compatibility of II.3.65 and the real coordinate projections -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 220000

open Set Filter Function
open scoped Topology Classical
namespace ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Picard.Torus

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open AlgebraicGeometry ANNS.ChapterII ANNS.ChapterII.Ringed
open OrderedCech OrderedCech.Comparison OrderedCech.TopologicalComparison
open ANNS.ChapterIII.UedaEstimate ANNS.ChapterIII.UedaEstimate.Cech
attribute [local instance] OrderedCech.has_ext realModule
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 5600
variable {X : TopCat.{0}}


open LocalDeRham (constantCohomology constantIso scalars)
open Oka.Grauert.Serre (mult)
abbrev coeffH (X : TopCat.{0}) := (LocalDeRham.H X 1).obj (LocalDeRham.constants X)
@[instance_reducible] def asReal (X : TopCat.{0}) : Module ℝ (coeffH X) :=
  Module.restrictScalars ℝ ℂ _
attribute [local instance] asReal

theorem tower (X : TopCat.{0}) : IsScalarTower ℝ ℂ (coeffH X) :=
  IsScalarTower.restrictScalars ℝ ℂ _

theorem coord_smul (r : ℝ) (z : coeffH X) (p : ℂ →+ ℝ)
    (hp : ∀ w,p (r * w) = r * p w) :
    onClass X p (constantCohomology X 1 (r • z)) =
      r • onClass X p (constantCohomology X 1 z) := by
  let M := LocalDeRham.constants X
  let u := (constantIso X).hom
  let t := scalars X r
  have he : mult M t ≫ u ≫ change X p = (u ≫ change X p) ≫ change X (scale r) := by
    ext V a
    apply Subtype.ext
    funext y
    exact hp (a.val y)
  let w : (Underlying.D (LocalDeRham.Coeff X) 1).obj M := z
  change Sheaf.H.map (change X p) 1 (Sheaf.H.map u 1 (Underlying.compare M 1 (t • w))) =
    Sheaf.H.map (change X (scale r)) 1
      (Sheaf.H.map (change X p) 1 (Sheaf.H.map u 1 (Underlying.compare M 1 w)))
  rw [CartanSerre.compare_smul,← Sheaf.H.map_comp_apply u,← Sheaf.H.map_comp_apply,
    he,Sheaf.H.map_comp_apply,Sheaf.H.map_comp_apply]

def realParts (X : TopCat.{0}) :
    coeffH X ≃ₗ[ℝ] Class X ℝ × Class X ℝ where
  __ := (constantCohomology X 1).trans (parts X)
  map_smul' r x := by
    apply Prod.ext
    · exact coord_smul r x p₀ fun w => by change (↑r * w).re = r * w.re; simp
    · exact coord_smul r x p₁ fun w => by change (↑r * w).im = r * w.im; simp

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Picard.Torus
