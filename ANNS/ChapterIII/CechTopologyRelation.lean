module

public import ANNS.ChapterIII.CechClosedConditions
public import ANNS.ChapterI.CohomologyOpenMapping

/-! # ANNS III.2.161, (218) and A.1.6. The topology of a comparison given by a closed linear system -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set Function Topology

namespace ANNS.ChapterIII.SectionTopology.Cech
open ANNS ANNS.CompactCohomology

variable {A E F : Type}
variable [AddCommGroup A] [Module ℂ A] [UniformSpace A] [IsUniformAddGroup A]
variable [PolynormableSpace ℂ A] [CompleteSpace A] [FirstCountableTopology A]
variable [Module ℝ A] [IsScalarTower ℝ ℂ A] [ContinuousSMul ℝ A]
variable [AddCommGroup E] [Module ℂ E] [UniformSpace E] [IsUniformAddGroup E]
variable [PolynormableSpace ℂ E] [CompleteSpace E] [FirstCountableTopology E]
variable [Module ℝ E] [IsScalarTower ℝ ℂ E]
variable [AddCommGroup F] [Module ℂ F] [UniformSpace F] [IsUniformAddGroup F]
variable [CompleteSpace F] [FirstCountableTopology F]
variable [Module ℝ F] [IsScalarTower ℝ ℂ F] [ContinuousSMul ℂ F] [T2Space F]

variable {X : Type*} {G : Type} [AddCommGroup G] [Module ℂ G] [UniformSpace G]
variable [IsUniformAddGroup G] [CompleteSpace G] [FirstCountableTopology G]
variable [Module ℝ G] [IsScalarTower ℝ ℂ G] [ContinuousSMul ℂ G] [T2Space G]


open ANNS.ChapterIII.CechLadder
variable [PolynormableSpace ℂ F] [PolynormableSpace ℂ G]

theorem topology_of_relation (p : F → X) (q : G → X) (sp : Surjective p)
    (R : F → E → G → Prop) (s : ℤ)
    (linear : Condition (fun z : F × E × G => R z.1 z.2.1 z.2.2))
    (exists_lift : ∀ v, ∃ w x, R v w x)
    (agree : ∀ v w x, R v w x → p v = q (s • x))
    (b : A →L[ℂ] G) (kernel : ∀ y z, q y = q z ↔ ∃ a, b a = z-y) :
    TopologicalSpace.coinduced p inferInstance = TopologicalSpace.coinduced q inferInstance := by
  let _ : CompleteSpace linear.space := linear.closed.completeSpace_coe
  let _ : FirstCountableTopology linear.space :=
    IsInducing.firstCountableTopology (f := linear.space.subtype) .subtypeVal
  let _ : IsUniformAddGroup linear.space := linear.space.toAddSubgroup.isUniformAddGroup
  let _ : ContinuousSMul ℝ linear.space := IsScalarTower.continuousSMul ℂ
  let f := (ContinuousLinearMap.fst ℂ F (E × G)).comp linear.space.subtypeL
  let g := s • ((ContinuousLinearMap.snd ℂ E G).comp
    ((ContinuousLinearMap.snd ℂ F (E × G)).comp linear.space.subtypeL))
  refine common_lifts_mod p q f g ?_ sp (fun z => agree _ _ _ z.property) b kernel
  intro v
  obtain ⟨w,x,h⟩ := exists_lift v
  exact ⟨⟨(v,w,x),h⟩,rfl⟩

end ANNS.ChapterIII.SectionTopology.Cech
