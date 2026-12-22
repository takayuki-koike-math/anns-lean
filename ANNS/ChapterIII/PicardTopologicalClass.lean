module

public import ANNS.ChapterIII.PicardExactSequence
public import ANNS.ChapterIII.ComplexLocalCompact
public import ANNS.ChapterIII.SpaceBundleClasses

/-! # ANNS III.2.137. The forgetful map to topological line bundles and the sign of the first Chern class -/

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

open ContinuousAtlas (lineAddEquiv chernAddEquiv)
open scoped ContinuousAtlas

def continuousCech : Classes R →+ Global (ExponentialSequence.units R.space.toTopCat) 1 :=
  (globalCoeff (unitValues h) 1).hom.comp (remark_3_104 _).toAddMonoidHom

def forget : Classes R →+ ANNS.LineClass.Lines R.space :=
  (lineAddEquiv R.space.toTopCat).symm.toAddMonoidHom.comp (continuousCech h)

theorem forget_cech (L : Classes R) :
    lineAddEquiv R.space.toTopCat (forget h L) = continuousCech h L :=
  AddEquiv.apply_symm_apply _ _

theorem c1_continuous [T2Space R.space] [ParacompactSpace R.space] (L : Classes R) :
    c1 h L = ExponentialSequence.example_3_86 R.space.toTopCat (continuousCech h L) := by
  let X := R.space.toTopCat
  let y := remark_3_104 _ L
  refine (same_boundary h 1 (picIso R L)).symm.trans ?_
  exact congrArg (connectingS (ExponentialSequence.sequence_exact X) 1)
    (global_natural (unitValues h) 1 y).symm

theorem c1_forget [T2Space R.space] [ParacompactSpace R.space] (L : Classes R) :
    c1 h L = chernAddEquiv R.space.toTopCat (forget h L) := by
  rw [c1_continuous,chernAddEquiv,AddEquiv.trans_apply,forget_cech]

theorem c1_eq_iff (L M : Classes R) : c1 h L = c1 h M ↔ forget h L = forget h M := by
  let _ := h.hausdorff
  let _ := h.countable
  let _ := remark_2_30 h
  rw [c1_forget,c1_forget,(chernAddEquiv R.space.toTopCat).injective.eq_iff]

theorem mem_iff (L : Classes R) : L ∈ Pic0 h ↔ forget h L = 0 := by
  rw [definition_2_137]
  simpa only [map_zero] using c1_eq_iff h L 0

theorem reduced_iff (hr : Reduced R) (L : SpaceBundle.BundleClasses h hr 1) :
    SpaceBundle.lines h hr L ∈ Pic0 h ↔
      (lineAddEquiv R.space.toTopCat).symm
        (globalCoeff (unitValues h) 1 (SpaceBundle.lineCech h hr L)) = 0 :=
  mem_iff h _

end Picard

end AnalyticGeometry

end ANNS.ChapterIII.ComplexGeometry
