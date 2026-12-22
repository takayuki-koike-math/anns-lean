module

public import ANNS.ChapterIII.CechQuotientInverse
public import ANNS.ChapterI.CohomologyOpenMapping

/-! # ANNS III.2.161, (218) and A.1.6. Two quotient maps admitting a common space of lifts -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set Function Topology

namespace ANNS.ChapterIII.SectionTopology.Cech
open ANNS ANNS.CompactCohomology

variable {A E F : Type*}
variable [AddCommGroup A] [Module ℂ A] [UniformSpace A] [IsUniformAddGroup A]
variable [PolynormableSpace ℂ A] [CompleteSpace A] [FirstCountableTopology A]
variable [Module ℝ A] [IsScalarTower ℝ ℂ A] [ContinuousSMul ℝ A]
variable [AddCommGroup E] [Module ℂ E] [UniformSpace E] [IsUniformAddGroup E]
variable [PolynormableSpace ℂ E] [CompleteSpace E] [FirstCountableTopology E]
variable [Module ℝ E] [IsScalarTower ℝ ℂ E] [ContinuousSMul ℝ E]
variable [AddCommGroup F] [Module ℂ F] [UniformSpace F] [IsUniformAddGroup F]
variable [CompleteSpace F] [FirstCountableTopology F]
variable [Module ℝ F] [IsScalarTower ℝ ℂ F] [ContinuousSMul ℂ F] [T2Space F]

variable {X : Type*} {G : Type*} [AddCommGroup G] [Module ℂ G] [UniformSpace G]
variable [IsUniformAddGroup G] [CompleteSpace G] [FirstCountableTopology G]
variable [Module ℝ G] [IsScalarTower ℝ ℂ G] [ContinuousSMul ℂ G] [T2Space G]

theorem frechet_quotient (f : E →L[ℂ] F) (h : Surjective f) : IsQuotientMap f := by
  let _ : LocallyConvexSpace ℝ E := (PolynormableSpace.withSeminorms ℂ E).toLocallyConvexSpace
  let _ : ContinuousSMul ℝ F := IsScalarTower.continuousSMul ℂ
  exact (FrechetOpen.isOpenMap_frechet (f.restrictScalars ℝ) h).isQuotientMap f.continuous h

theorem common_lifts (p : F → X) (q : G → X)
    (f : E →L[ℂ] F) (g : E →L[ℂ] G) (sf : Surjective f) (sg : Surjective g)
    (e : ∀ x, p (f x) = q (g x)) :
    TopologicalSpace.coinduced p inferInstance = TopologicalSpace.coinduced q inferInstance := by
  exact (congrArg (TopologicalSpace.coinduced p) (frechet_quotient f sf).eq_coinduced).trans
    ((coinduced_compose).trans ((congrArg (fun t => TopologicalSpace.coinduced t inferInstance)
      (show p ∘ f = q ∘ g from funext e)).trans
        (coinduced_compose.symm.trans (congrArg (TopologicalSpace.coinduced q)
          (frechet_quotient g sg).eq_coinduced.symm))))

/-- The second projection only has to be onto modulo coboundaries. -/
theorem common_lifts_mod (p : F → X) (q : G → X)
    (f : E →L[ℂ] F) (g : E →L[ℂ] G) (sf : Surjective f) (sp : Surjective p)
    (e : ∀ x, p (f x) = q (g x)) (b : A →L[ℂ] G)
    (k : ∀ y z, q y = q z ↔ ∃ a, b a = z-y) :
    TopologicalSpace.coinduced p inferInstance = TopologicalSpace.coinduced q inferInstance := by
  let l := f.comp (ContinuousLinearMap.fst ℂ E A)
  let r := g.coprod b
  refine common_lifts p q l r (fun x => ?_) (fun y => ?_) (fun x => ?_)
  · obtain ⟨t,ht⟩ := sf x
    exact ⟨(t,0),ht⟩
  · obtain ⟨z,hz⟩ := sp (q y)
    obtain ⟨v,hv⟩ := sf z
    obtain ⟨a,ha⟩ := (k _ _).mp ((e v).symm.trans ((congrArg p hv).trans hz))
    exact ⟨(v,a),show g v + b a = y by rw [ha,add_sub_cancel]⟩
  · refine (e x.1).trans ((k _ _).mpr ⟨x.2,?_⟩)
    exact (add_sub_cancel_left (g x.1) (b x.2)).symm

end ANNS.ChapterIII.SectionTopology.Cech
