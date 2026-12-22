module

public import ANNS.ChapterIII.PicardTopologicalClass

/-! # ANNS III.2.137. The topological bundle obtained by evaluating the original transition functions -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
namespace ANNS.ChapterIII.ComplexGeometry

open AlgebraicGeometry ANNS.ChapterII ANNS.ChapterII.Ringed ComplexTangent Filter Set
open scoped Topology Manifold ContDiff Classical
open Coherence ANNS.ChapterII.SheafModules

variable {R T : LocRingSpC} {x : R.space} {U V W : Opens R.space} {n m k : ℕ}

namespace AnalyticGeometry

open QuotientCoherence (germAt germAt_res)

variable {A B : Set R.space} {D : Opens (H n)}

open LocalCoordinates

namespace Picard
open ANNS.LineClass (Exp period period_ne)
open Function
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 4600
set_option maxHeartbeats 1800000

open OrderedCech OrderedCech.Comparison OrderedCech.TopologicalComparison
attribute [local instance] has_ext
open Potentials.FlatLines (hol UnitSec toUnit ScalarGerms scalar_section scalar_ext)
set_option synthInstance.maxHeartbeats 260000

open Descent
open Potentials.FlatLines (comparison)
variable (h : IsComplexSpace R)

open scoped ContinuousAtlas
variable (B : Descent.Atlas R.space.toRingedSpace)

abbrev evaluated :=
  cm B.U (unitValues h) 1 B.a

theorem evaluated_closed :
    d (ExponentialSequence.units R.space.toTopCat) B.U 1 (evaluated h B) = 0 := by
  rw [evaluated,d_cm,B.closed,map_zero]

def cocycle : ANNS.CousinData.Cocycle B.I R.space ℂˣ :=
  ContinuousAtlas.data (X:=R.space.toTopCat) B.total (evaluated h B) (evaluated_closed h B)

theorem evaluated_cech :
    ContinuousAtlas.cech (X:=R.space.toTopCat) (cocycle h B) =
      globalCoeff (unitValues h) 1 B.cech := by
  rw [cocycle,ContinuousAtlas.cech_data,Descent.Atlas.cech,globalCoeff_leg,cl_cm]

theorem transition (i j : B.I) (p : R.space) (hi : p ∈ B.U i) (hj : p ∈ B.U j) :
    ((cocycle h B).transition i j p : ℂ) =
      R.value (U:=B.U i ⊓ B.U j) ⟨p,hi,hj⟩ (B.g i j inf_le_left inf_le_right) := by
  let W := B.U i ⊓ B.U j
  let y : W := ⟨p,hi,hj⟩
  let g := edge (ExponentialSequence.units R.space.toTopCat).obj B.U (evaluated h B)
    i j (W:=W) inf_le_left inf_le_right
  have he : (cocycle h B).transition i j p = (g.val y).toMul :=
    ContinuousAtlas.extend_eq (X:=R.space.toTopCat) g y
  have hk : W ≤ meet B.U ![i,j] := by
    intro v hv k
    fin_cases k
    · exact hv.1
    · exact hv.2
  have ha : g = (unitValues h).hom.app (op W)
      (edge (hol R).obj B.U B.a i j inf_le_left inf_le_right) :=
    (ConcreteCategory.congr_hom ((unitValues h).hom.naturality (homOfLE hk).op)
      (B.a ![i,j])).symm
  rw [he,ha]
  rfl

def presentation : ANNS.CousinData.Presentation R.space ℂˣ ℂ :=
  ContinuousAtlas.glue (X:=R.space.toTopCat) B.total (evaluated h B) (evaluated_closed h B) ℂ

theorem presentation_eq {L : Classes R} (e : remark_3_104 _ L = B.cech) :
    forget h L = ContinuousAtlas.bundleClass (X:=R.space.toTopCat) (presentation h B) := by
  apply (ContinuousAtlas.lineAddEquiv R.space.toTopCat).injective
  rw [forget_cech]
  change globalCoeff (unitValues h) 1 (remark_3_104 _ L) =
    ContinuousAtlas.cech (X:=R.space.toTopCat) (cocycle h B)
  rw [evaluated_cech,e]

theorem c1_presentation [T2Space R.space] [ParacompactSpace R.space]
    {L : Classes R} (e : remark_3_104 _ L = B.cech) :
    c1 h L = ContinuousAtlas.chern (X:=R.space.toTopCat) (cocycle h B) := by
  rw [c1_forget,presentation_eq h B e]
  rfl

end Picard

end AnalyticGeometry

end ANNS.ChapterIII.ComplexGeometry
