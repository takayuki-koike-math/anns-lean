module

public import ANNSUedaBridge.FormalClosedModule
public import ANNSUedaBridge.FormalClosedIntrinsic

/-! # ANNS IV.2.17. Computing the inherited ideal powers in the cyclic stalk -/

@[expose] public section
open Set Function TopologicalSpace Filter Topology
namespace ANNS.ChapterIV.JetTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1550000
set_option synthInstance.maxHeartbeats 260000
set_option Elab.async false

open CategoryTheory Opposite AlgebraicGeometry
open ANNS.ChapterII Ringed ANNS.ChapterIII ComplexGeometry AnalyticGeometry
open Coherence QuotientCoherence
open scoped Classical
namespace FormalPrinciple.Change

variable {R : LocRingSpC} {J D : DefiningIdeal R} {C : Set R.space} {U V : Opens C}
    {x : R.space} {m n : ℕ} {A B : Opens R.space} {p : J.base}

namespace ClosedFormal
open JetStage

open FormalSpace.Completed ModuleTower Cartier.Pullback
variable {S T : LocRingSpC} {M N : Sh R}

theorem read_power (J D : DefiningIdeal R) (n : ℕ) (x : R.space) (z : LocalRing R x) :
    readStalk J.inclusionMap x z ∈ Powers.condition D (closedModule J) n x ↔
      z ∈ (D.atPoint x)^(n+1) ⊔ J.atPoint x := by
  have k : LinearMap.ker (readStalk J.inclusionMap x) = J.atPoint x :=
    Submodule.ext (fun a => (LinearMap.mem_ker).trans (read_ideal J x a))
  rw [Powers.condition,part,← Submodule.mem_comap,
    Submodule.comap_smul_top_of_surjective _ _ (read_onto J.presentation x),k]
  rw [Ideal.smul_eq_mul,Ideal.mul_top]

theorem germ_power (J D : DefiningIdeal R) (n : ℕ) (p : J.base)
    (z : LocalRing R p.val) :
    J.germRestrict p z ∈ (thick (imageIdeal J D) n).atPoint p ↔
      z ∈ (D.atPoint p.val)^(n+1) ⊔ J.atPoint p.val := by
  unfold thick imageIdeal
  rw [power_at,extended_stalk,← Ideal.map_pow]
  change J.germRestrict p z ∈ ((D.atPoint p.val)^(n+1)).map (J.germRestrict p) ↔ _
  rw [← Ideal.mem_comap,
    Ideal.comap_map_of_surjective _ (J.germRestrict_surjective p)]
  rw [← J.germRestrict_ker p]
  rfl

end ClosedFormal
end FormalPrinciple.Change
end
end ANNS.ChapterIV.JetTopology
