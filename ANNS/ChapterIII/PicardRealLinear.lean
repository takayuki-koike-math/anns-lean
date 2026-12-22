module

public import ANNS.ChapterIII.PicardRealPeriods
public import ANNS.ChapterIII.CartanSerreScalars

/-! # ANNS III.2.138. Real linearity of the inclusion of constants in the structure sheaf -/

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
open LocalCoordinates Coherence ANNS.ChapterII.SheafModules
open QuotientCoherence (germAt germAt_res)
open Potentials.FlatLines (loc hol inclusion sheafI sheafI_map sheaf_injective)
variable {R : LocRingSpC} {x : R.space} {U : Opens R.space}

open Oka.Grauert.Serre (mult complexModule)

@[instance_reducible] def complexOnO (R : LocRingSpC) : Module ℂ (Hs (O R) 1) :=
  complexModule R.scalar (SheafOfModules.unit (structureSheaf R)) 1

attribute [local instance] complexOnO

@[instance_reducible] def realOnO (R : LocRingSpC) : Module ℝ (Hs (O R) 1) :=
  Module.restrictScalars ℝ ℂ _

attribute [local instance] realOnO

theorem towerOnO (R : LocRingSpC) : IsScalarTower ℝ ℂ (Hs (O R) 1) :=
  IsScalarTower.restrictScalars ℝ ℂ _

theorem real_square (R : LocRingSpC) (r : ℝ) :
    change R.space.toTopCat (scale r) ≫ reals R =
      reals R ≫ mult (SheafOfModules.unit (structureSheaf R)) (R.scalar r) := by
  ext V s
  apply TopCat.Presheaf.section_ext R.space.sheaf
  intro p hp
  let y : V.unop := ⟨p,hp⟩
  let c := Complex.ofRealHom.toAddMonoidHom
  refine (constants_germ R c ((change R.space.toTopCat (scale r)).hom.app V s) y).trans ?_
  change scalar R p ((↑(r * s.val y) : ℂ)) =
    germAt R hp (R.space.presheaf.map (homOfLE (le_top : V.unop ≤ ⊤)).op (R.scalar r) *
      constantsOn R c V.unop s)
  rw [Complex.ofReal_mul,map_mul,map_mul,germAt_res le_top hp,constants_germ R c s y]
  rfl

def realLinear (R : LocRingSpC) : Class R.space.toTopCat ℝ →ₗ[ℝ] Hs (O R) 1 where
  __ := realMap R
  map_smul' r x := by
    change Sheaf.H.map (reals R) 1 (Sheaf.H.map (change _ (scale r)) 1 x) = _
    rw [← Sheaf.H.map_comp_apply,real_square,Sheaf.H.map_comp_apply]
    rfl


end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Picard.Torus
