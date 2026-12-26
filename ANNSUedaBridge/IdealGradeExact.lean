module

public import ANNSUedaBridge.IdealGradeProjection

/-! # ANNS IV.2.5. Exact -/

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

theorem stalk_exact (J : DefiningIdeal R) (n : ℕ) (x : R.space) :
    Function.Exact (atMap (step J n) x) (atMap (projection J n) x) := by
  intro z
  rw [projection_zero,← power_at,← value_range]
  constructor
  · rintro ⟨a,ha⟩
    exact ⟨a,value_injective _ _ ((step_value J n x a).trans ha)⟩
  · rintro ⟨a,rfl⟩
    exact ⟨a,(step_value J n x a).symm⟩

theorem step_projection (J : DefiningIdeal R) (n : ℕ) : step J n ≫ projection J n = 0 := by
  apply SheafOfModules.hom_ext
  ext U s
  apply sec_ext (R:=R) (M:=push (thick J 0) (piece J n)) (B:=U.unop)
  intro x b
  change atGerm _ b ((projection J n).val.app U ((step J n).val.app U s)) = atGerm _ b 0
  rw [← atGerm_map,← atGerm_map,map_zero]
  exact (stalk_exact J n x _).mpr ⟨_,rfl⟩

abbrev sequence (J : DefiningIdeal R) (n : ℕ) :=
  ShortComplex.mk (step J n) (projection J n) (step_projection J n)

theorem short (J : DefiningIdeal R) (n : ℕ) : (sequence J n).ShortExact := by
  have m : Mono (step J n) := by
    apply (TensorStalk.mono_iff (X:=R.space.toRingedSpace) _).mpr
    intro x a b e
    exact value_injective _ _ ((step_value J n x a).symm.trans
      ((congrArg (value (powerIdeal J n) x) e).trans (step_value J n x b)))
  exact ShortComplex.ShortExact.mk'
    ((TensorStalk.exact_iff (X:=R.space.toRingedSpace) (sequence J n)).mpr
      (stalk_exact J n)) m (projection_epi J n)

end IdealGrade
end ANNS.ChapterIV.SteinLimit
