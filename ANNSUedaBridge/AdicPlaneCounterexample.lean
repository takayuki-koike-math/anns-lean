module

public import ANNSUedaBridge.AdicPlaneCompare

/-! # ANNS IV.2.20. The actual stalk comparison is injective but misses the series with accumulating poles -/

@[expose] public section
open Set Function TopologicalSpace Filter Topology
namespace ANNS.ChapterIV.JetTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1760000
set_option synthInstance.maxHeartbeats 270000
set_option Elab.async false

open CategoryTheory Opposite AlgebraicGeometry
open ANNS.ChapterII Ringed ANNS.ChapterIII ComplexGeometry AnalyticGeometry
open Coherence QuotientCoherence
open scoped Classical
namespace Cylinder.Plane
open FormalPrinciple.Change

open Oka (HolGerm)
variable {U V : Opens E} {p : E}

open Tower
open Oka.Preparation
variable {z : ℂ} {f : E → ℂ}

variable {A B : Opens ℂ}

open CommonDomain

open TopCat

def germs (z : ℂ) : CommonDomain.formal.stalk z ≃+* Stalk z :=
  RingEquiv.ofBijective (stalkIso z).hom.hom (ConcreteCategory.bijective_of_isIso _)

theorem compare_value (a : CommonDomain.formal.stalk (0:ℂ)) :
    expand 0 (canonical 0 (germs 0 a)) = CommonDomain.compare 0 a := square a

theorem inverse_square (a : Stalk 0) :
    CommonDomain.compare 0 ((germs 0).symm a) = expand 0 (canonical 0 a) := by
  rw [← compare_value,RingEquiv.apply_symm_apply]

theorem canonical_injective : Injective (canonical 0) := by
  intro a b e
  apply (germs 0).symm.injective
  apply CommonDomain.compare_injective
  rw [inverse_square,inverse_square,e]

def missing : Jets 0 := (expand 0).symm CommonDomain.poles

theorem not_represented : missing ∉ (canonical 0).range := by
  rintro ⟨a,e⟩
  apply CommonDomain.omitted
  exact ⟨(germs 0).symm a,by rw [inverse_square,e,missing,RingEquiv.apply_symm_apply]⟩

/-- This map is evaluation of germs of the completed sheaf at the origin
in the completion of the actual analytic local ring. -/
theorem remark_2_20 : Injective (canonical 0) ∧ ¬ Surjective (canonical 0) :=
  ⟨canonical_injective,fun h => not_represented (h missing)⟩

end Cylinder.Plane
end
end ANNS.ChapterIV.JetTopology
