module

public import ANNS.ChapterIII.CoherentCechQuotient
public import ANNS.ChapterI.CohomologyOpenMapping

/-! # ANNS III.2.161, (218) and A.1.6. Bijective comparisons on kernel quotients -/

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
variable (r : E →L[ℂ] F) (S : Submodule ℂ E) (b : A →L[ℂ] F)
variable (h : S ≤ b.range.comap r.toLinearMap)

include h in
/-- Openness is applied to cycles and the preceding cochain space. The two
quotients can have nonclosed zero. -/
theorem quotient_inverse (e : (E ⧸ S) ≃ₗ[ℂ] (F ⧸ b.range))
    (he : ∀ x,e (S.mkQ x) = b.range.mkQ (r x)) :
    Continuous e.symm := by
  have hs : Surjective (inducedMap r S b h) := by
    intro z
    obtain ⟨x,hx⟩ := e.surjective z
    obtain ⟨u,rfl⟩ := S.mkQ_surjective x
    exact ⟨S.mkQ u,(he u).symm.trans hx⟩
  have ht := transfer_surjective r S b h hs
  let _ : LocallyConvexSpace ℝ (E × A) :=
    (PolynormableSpace.withSeminorms ℂ (E × A)).toLocallyConvexSpace
  let _ : ContinuousSMul ℝ F := IsScalarTower.continuousSMul ℂ
  have ho : IsOpenMap (transfer r b) :=
    FrechetOpen.isOpenMap_frechet ((transfer r b).restrictScalars ℝ) ht
  have hq := b.range.isQuotientMap_mkQ.comp (ho.isQuotientMap (transfer r b).continuous ht)
  apply hq.continuous_iff.mpr
  have hn : e.symm ∘ (b.range.mkQ ∘ transfer r b) =
      fun p : E × A => S.mkQ (-p.1) := by
    funext p
    apply e.injective
    rw [comp_apply,comp_apply,e.apply_symm_apply,he]
    change b.range.mkQ (-r p.1 + b p.2) = _
    have hz : b.range.mkQ (b p.2) = 0 := (Submodule.Quotient.mk_eq_zero _).mpr ⟨p.2,rfl⟩
    rw [map_add,hz,add_zero,map_neg,map_neg,map_neg]
  rw [hn]
  exact S.isQuotientMap_mkQ.continuous.comp continuous_fst.neg

end ANNS.ChapterIII.SectionTopology.Cech
