module

public import ANNSUedaBridge.FormalIVPullCoherent
public import ANNSUedaBridge.FiniteModelProposition

/-! # ANNS IV.2.5. Inclusion -/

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

def value (J : DefiningIdeal R) (x : R.space) :
    At J.asModule x →ₗ[LocalRing R x] LocalRing R x where
  toFun z := (forgetStalk R x).symm (J.inclusion x z)
  map_add' _ _ := by simp
  map_smul' a z := by
    rw [scalar (M := J.asModule)]
    change (forgetStalk R x).symm (J.inclusion x (forgetStalk R x a • _)) =
      a * (forgetStalk R x).symm (J.inclusion x z)
    rw [map_smul,smul_eq_mul,map_mul,RingEquiv.symm_apply_apply]

theorem value_injective (J : DefiningIdeal R) (x : R.space) : Injective (value J x) := by
  intro u v e
  apply at_injective (R:=R) J.sub.ι x
  exact (unitStalk (ComplexGeometry.structureSheaf R) x).symm.injective
    ((forgetStalk R x).symm.injective e)

theorem value_range (J : DefiningIdeal R) (x : R.space) :
    LinearMap.range (value J x) = J.atPoint x := by
  ext z
  change (∃ w, (forgetStalk R x).symm (J.inclusion x w) = z) ↔
    ∃ w, J.inclusion x w = forgetStalk R x z
  exact exists_congr fun _ => RingEquiv.symm_apply_eq _
theorem kernel_criterion (J : DefiningIdeal R) (n : ℕ) (x : R.space)
    (z : At (powerIdeal J n).asModule x) :
    z ∈ (thick J 0).atPoint x • (⊤ : Submodule (LocalRing R x) (At (powerIdeal J n).asModule x)) ↔
      value (powerIdeal J n) x z ∈ J.atPoint x ^ (n+1) := by
  have aux (P : Submodule (LocalRing R x) (At (powerIdeal J n).asModule x)) :
      z ∈ P ↔ value (powerIdeal J n) x z ∈ P.map (value (powerIdeal J n) x) := by
    constructor
    · exact fun hz => ⟨z,hz,rfl⟩
    · rintro ⟨w,hw,e⟩
      exact (value_injective _ _ e) ▸ hw
  rw [aux,
    Submodule.map_smul'',Submodule.map_top,value_range,power_at J n]
  have e : (thick J 0).atPoint x = J.atPoint x := (power_at J 1 x).trans (pow_one _)
  rw [e,pow_succ']
  rfl

end IdealGrade
end ANNS.ChapterIV.SteinLimit
