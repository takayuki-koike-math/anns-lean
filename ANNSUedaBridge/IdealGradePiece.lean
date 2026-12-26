module

public import ANNSUedaBridge.IdealGradeScalars

/-! # ANNS IV.2.5. Piece -/

@[expose] public section
noncomputable section
open Function Set
open scoped Classical
namespace ANNS.ChapterIV.SteinLimit
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 240000
set_option maxRecDepth 5200

open CategoryTheory Opposite AlgebraicGeometry TopologicalSpace Filter Topology
open ANNS.ChapterII Ringed ANNS.ChapterIII ComplexGeometry AnalyticGeometry
open Coherence QuotientCoherence
open ANNS.ChapterIV.JetTopology
open FormalPrinciple.Change

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option Elab.async false

open Intrinsic JetStage
open FormalSpace.Completed ModuleTower Cartier.Pullback
open CategoryTheory.Limits
open FormalModules ANNS.ChapterIV
namespace IdealGrade

variable {R : LocRingSpC}

/-- Pull the actual ideal power back along the zeroth jet, without reduction. -/
abbrev piece (J : DefiningIdeal R) (n : ℕ) : Sh (thick J 0).object :=
  restrictModule (thick J 0) (powerIdeal J n).asModule

abbrev conormal (J : DefiningIdeal R) := piece J 1

theorem coherent (J : DefiningIdeal R) (h : IsComplexSpace R) (k : J.IsCoherent)
    (n : ℕ) : Coherent (piece J n) :=
  pull_coherent _ (coherent_power h k n) (jet_complex h k 0).coherent

def powerZero (J : DefiningIdeal R) : (powerIdeal J 0).asModule ≅ ringModule R := by
  let f := (powerIdeal J 0).sub.ι
  have epi : Epi f := by
    apply (TensorStalk.epi_iff (X:=R.space.toRingedSpace) f).mpr
    intro x w
    let z := (forgetStalk R x).symm ((unitStalk (ComplexGeometry.structureSheaf R) x).symm w)
    have e : z ∈ LinearMap.range (value (powerIdeal J 0) x) := by
      rw [value_range,power_at,pow_zero,Ideal.one_eq_top]
      exact Submodule.mem_top
    obtain ⟨a,ha⟩ := e
    exact ⟨a,(unitStalk (ComplexGeometry.structureSheaf R) x).symm.injective
      ((forgetStalk R x).symm.injective ha)⟩
  have : IsIso f := isIso_of_mono_of_epi f
  exact asIso f

def zeroIso (J : DefiningIdeal R) : piece J 0 ≅ ringModule (thick J 0).object :=
  (Modules.inverse (thick J 0).ambient).mapIso (powerZero J) ≪≫ ringPull _

end IdealGrade
end ANNS.ChapterIV.SteinLimit
