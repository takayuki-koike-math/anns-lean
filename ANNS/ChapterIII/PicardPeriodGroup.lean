module

public import ANNS.ChapterIII.PicardExactSequence

/-! # ANNS III.2.137. The canonical quotient of H¹ of the structure sheaf by integral periods -/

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

def periodMap : Hs (O R) 1 →+ Pic0 h :=
  (toPic h).codRestrict (Pic0 h) (c1_zero h)

theorem periodMap_surjective : Surjective (periodMap h) := by
  intro y
  obtain ⟨x,hx⟩ := (c1_iff h y.val).mp y.property
  exact ⟨x,Subtype.ext hx⟩

theorem periodMap_kernel : (periodMap h).ker = periodGroup R := by
  ext x
  change periodMap h x = 0 ↔ ∃ y, integralPeriods R y = x
  rw [← toPic_iff h]
  exact ⟨fun h0 => congrArg Subtype.val h0,fun h0 => Subtype.ext h0⟩

set_option synthInstance.maxHeartbeats 40000
section
variable {V : Type} {W : Type*} [AddCommGroup V] [AddCommGroup W]
    (L : AddSubgroup V) (f : V →+ W) (hs : Surjective f) (he : f.ker = L)

def quotientIso (hs : Surjective f) (he : f.ker = L) : W ≃+ V ⧸ L :=
  (QuotientAddGroup.quotientKerEquivOfSurjective f hs).symm.trans
    (QuotientAddGroup.quotientAddEquivOfEq he)

theorem quotientIso_mk (x : V) :
    (quotientIso L f hs he).symm (QuotientAddGroup.mk x) = f x := rfl

end

def formula_194 : Pic0 h ≃+ Hs (O R) 1 ⧸ periodGroup R :=
  quotientIso (periodGroup R) (periodMap h) (periodMap_surjective h) (periodMap_kernel h)

theorem formula_194_mk (x : Hs (O R) 1) :
    (formula_194 h).symm (QuotientAddGroup.mk x) = periodMap h x :=
  quotientIso_mk (periodGroup R) (periodMap h) (periodMap_surjective h) (periodMap_kernel h) x

theorem formula_194_period (x : Hs (O R) 1) :
    formula_194 h (periodMap h x) = QuotientAddGroup.mk x :=
  (congrArg (formula_194 h) (formula_194_mk h x).symm).trans
    ((formula_194 h).apply_symm_apply _)

end Picard

end AnalyticGeometry

end ANNS.ChapterIII.ComplexGeometry
