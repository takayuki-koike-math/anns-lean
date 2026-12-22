module

public import ANNS.ChapterIII.LocalLimitPairing

/-! # ANNS III.2.118. Identifying the given real distribution with the locally integrable limit -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 900000
set_option synthInstance.maxHeartbeats 210000

namespace ANNS.ChapterIII.LocalDolbeault

open MeasureTheory Metric TopologicalSpace Function Filter Set ComplexTangent Bidegree
open scoped Topology ContDiff Convolution ComplexConjugate Classical TensorProduct
open OneOne Wirtinger

variable {n p q : ℕ} {Ω U V : Opens (H n)}
    {x y z : H n} {f g : H n → ℂ} {i j : Fin n}

namespace Regularization
open Plurisubharmonic Plurisubharmonic.Mollifier Plurisubharmonic.Representation

set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 260000

variable (T : Current Ω) (χ : Test Ω) {s t r : ℝ} {g : H n → ℝ}

open Plurisubharmonic.PotentialCurrent Positivity Hypersurface

def Matches (i : V ≤ Ω) (g : H n → ℝ) : Prop :=
  ∀ φ : RTest V,(restrictScalar i T (complexify V φ)).re = ∫ z,g z * φ z

variable {T χ}

theorem Patch.small (a : Patch x r χ) : disk x r ≤ Ω :=
  le_trans (show disk x r ≤ disk x (5*r) from ball_subset_ball (by linarith [a.pos]))
    (show disk x (5*r) ≤ Ω from ball_subset_closedBall.trans a.large)

theorem matches_limit (h : TracePositive T) (a : Patch x r χ) :
    ∃ f : H n → ℝ, Integrable f ∧ Matches T a.small f := by
  obtain ⟨f,hf,he⟩ := finite_limit h a
  refine ⟨f,hf,fun φ ↦ ?_⟩
  rw [← he φ]
  have hm : ∀ z, χ z * ((φ z : ℝ) : ℂ) =
      (TestFunction.monoCLM ℂ (complexify (disk x r) φ) : Test Ω) z := by
    intro z
    rw [extend_eq a.small,complexify_eval]
    by_cases hz : z ∈ disk x r
    · rw [a.one z (closedBall_subset_closedBall (by linarith [a.pos]) (ball_subset_closedBall hz)),
        one_mul]
    simp [show φ z = 0 from φ.zero_on_compl hz]
  rw [paired _ _ _ _ _ hm]
  rfl

variable {i : V ≤ Ω}

theorem on_real_tests (h : barCurrent Ω T = T) (φ : RTest V) (i : V ≤ Ω) :
    restrictScalar i T (complexify V φ) = ((restrictScalar i T (complexify V φ)).re : ℂ) := by
  let ψ : Test Ω := TestFunction.monoCLM ℂ (complexify V φ)
  have e : barTest ψ = ψ := by
    apply TestFunction.ext
    intro z
    unfold ψ
    rw [barTest_apply,extend_eq i,complexify_eval,Complex.conj_ofReal]
  have ht : conj (T (barTest ψ)) = T ψ := congrArg (fun S : Current Ω ↦ S ψ) h
  rw [e] at ht
  change T ψ = ((T ψ).re : ℂ)
  refine Complex.ext rfl ?_
  rw [Complex.ofReal_im]
  have hh := congrArg Complex.im ht
  rw [Complex.conj_im] at hh
  linarith

theorem Matches.regular (hg : Matches T i g) (hi : Integrable g) (h : barCurrent Ω T = T) :
    restrictScalar i T = Bidegree.regular MeasureTheory.volume V (lift g) := by
  have hj : LocallyIntegrableOn (lift g) V MeasureTheory.volume :=
    Complex.ofRealCLM.locallyIntegrableOn_comp (hi.locallyIntegrable.locallyIntegrableOn _)
  have he (φ : RTest V) : restrictScalar i T (complexify V φ) =
      Bidegree.regular MeasureTheory.volume V (lift g) (complexify V φ) := by
    rw [on_real_tests h φ i,hg φ,regular_apply MeasureTheory.volume hj,← integral_complex_ofReal]
    simp only [complexify_eval,Complex.ofReal_mul,lift]
  apply ContinuousLinearMap.ext
  intro φ
  rw [← expand φ,map_add,map_smul,he,he,map_add,map_smul]

end Regularization

end ANNS.ChapterIII.LocalDolbeault
