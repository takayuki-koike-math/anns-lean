module

public import ANNS.ChapterI.EllipticDistributionPotential
public import ANNS.ChapterI.EllipticExpressionTranspose

/-! # ANNS I.8.40 in a local frame, with the usual complex-linear distributions

The action of the operator is defined by the bilinear transpose. In particular derivatives fall on variable coefficients in the transposed equation.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 200000
open Set Function Filter Topology MeasureTheory
open scoped ContDiff

namespace ANNS.EllipticLocal
open SmoothFields SmoothPartials CoordinatePDE WeakJets CompactSobolev L2Translations

open scoped FourierTransform SchwartzMap RealInnerProductSpace ComplexConjugate
variable {n r m : ℕ} {A : Coefficients n r m} {x : Chart n}

open TopologicalSpace
variable {Ω : Opens (Chart n)} {U K : Set (Chart n)}
    {T : Fin r → LocalDistribution Ω} {g : Fin r → Chart n → ℂ}


def densityPair (u f : Chart n → ℂ) := ∫ y,u y * f y

theorem densityPair_eq (u f : Chart n → ℂ) :
    densityPair u f = testPair (fun y ↦ conj (u y)) f := by
  simp only [densityPair,testPair,starRingEnd_self_apply]

def IsRepresentative (T : Fin r → LocalDistribution Ω) (g : Fin r → Chart n → ℂ)
    (U : Set (Chart n)) : Prop :=
  ∀ a,∀ f : Chart n → ℂ,ContDiff ℝ ∞ f → HasCompactSupport f → tsupport f ⊆ U →
    distributionValue (T a) f = densityPair (g a) f

def DistributionEquation (U : Set (Chart n)) (A : Coefficients n r m)
    (T : Fin r → LocalDistribution Ω) (g : Fin r → Chart n → ℂ) : Prop :=
  ∀ K ⊆ U, IsCompact K → ∀ ψ : Fin r → Chart n → ℂ,(∀ b,ContDiff ℝ ∞ (ψ b)) →
    (∀ b,tsupport (ψ b) ⊆ K) →
      ∑ a,distributionValue (T a) (transposeSystem A ψ a) = ∑ b,densityPair (g b) (ψ b)

theorem smooth_transpose_test (hU : IsOpen U) (hA : SmoothCoefficients U A)
    (hk : K ⊆ U) (hK : IsCompact K) {φ : Fin r → Chart n → ℂ}
    (hf : ∀ b,ContDiff ℝ ∞ (φ b)) (hs : ∀ b,tsupport (φ b) ⊆ K) (a : Fin r) :
    ContDiff ℝ ∞ (transposeSystem A φ a) := by
  obtain ⟨B,hB,ht,_⟩ := transpose_system hU hA
  rw [← eq_of_carrier (ht φ hf a) ((run_support B hK.isClosed hs a).trans hk)
    ((transpose_support A hK.isClosed hs a).trans hk)]
  exact hB.run_test hU hk hK hf hs a

theorem regular_distribution (hU : IsOpen U) (hx : x ∈ U) (hu : U ⊆ Ω)
    (h : EllipticAt A x) (hA : SmoothCoefficients U A)
    (hg : ∀ a,ContDiffOn ℝ ∞ (g a) U) (he : DistributionEquation U A T g) :
    ∃ V : Set (Chart n),IsOpen V ∧ x ∈ V ∧ V ⊆ U ∧ ∃ b : Fin r → Chart n → ℂ,
      (∀ a,ContDiff ℝ ∞ (b a)) ∧ IsRepresentative T b V := by
  obtain ⟨B,hB,ht,_,hell⟩ := transpose_system hU hA
  have hq : SolvesByDuality U B (fun a ↦ distributionValue (T a))
      (fun a y ↦ conj (g a y)) := by
    intro L hl hL ψ hf hs
    simp only [← densityPair_eq]
    rw [← he L hl hL ψ hf hs]
    exact Finset.sum_congr rfl fun a _ ↦ congrArg (distributionValue (T a))
      (eq_of_carrier (ht ψ hf a) ((run_support B hL.isClosed hs a).trans hl)
        ((transpose_support A hL.isClosed hs a).trans hl))
  obtain ⟨W,hW,hxW,_,b,hb,hr⟩ := regular_of_duality hU hx hu (hell _ hx h) hB
    (fun a ↦ Complex.conjCLE.contDiff.comp_contDiffOn (hg a)) hq
  refine ⟨W ∩ U,hW.inter hU,⟨hxW,hx⟩,inter_subset_right,
    fun a y ↦ conj (b a y),fun a ↦ Complex.conjCLE.contDiff.comp (hb a),?_⟩
  intro a f hf hs ht
  exact hr a f hf hs (ht.trans inter_subset_left)

end ANNS.EllipticLocal
