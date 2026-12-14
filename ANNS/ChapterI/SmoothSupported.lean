module

public import ANNS.Foundations
public import ANNS.ChapterI.SmoothFunctionLimits
public import Mathlib.Analysis.Distribution.ContDiffMapSupportedIn

/-! # Fixed-support smooth functions, ANNS I.6.44

This uses mathlib's actual `ContDiffMapSupportedIn` and its original
countable derivative-seminorm topology. Completeness is proved by the
closed full-jet embedding; it is not supplied as an external input.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set Function Filter Topology TopologicalSpace
open scoped ContDiff Distributions

namespace ANNS.SmoothSupported

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable (K : Compacts E)

abbrev Space := ContDiffMapSupportedIn E ℂ ⊤ K

def fullJet : Space K →L[ℂ] (∀ m : ℕ, BoundedContinuousFunction E (E [×m]→L[ℝ] ℂ)) :=
  ContinuousLinearMap.pi (ContDiffMapSupportedIn.structureMapCLM ℂ ⊤)

theorem fullJet_isUniformEmbedding : IsUniformEmbedding (fullJet K) :=
  ContDiffMapSupportedIn.isUniformEmbedding_pi_structureMapCLM ℂ

/-- The global uniform limit of each derivative preserves both smoothness and fixed support. -/
theorem fullJet_range_closed : IsClosed (range (fullJet K)) := by
  classical
  apply IsSeqClosed.isClosed
  intro z g hz hzg
  choose f hf using hz
  have hzf : z = fun a ↦ fullJet K (f a) := funext (fun a ↦ (hf a).symm)
  rw [hzf] at hzg
  have hlim (m : ℕ) : Tendsto (fun a ↦ ContDiffMapSupportedIn.structureMapCLM ℂ ⊤ m (f a))
      atTop (𝓝 (g m)) := (continuous_apply m).tendsto g |>.comp hzg
  have hraw (m : ℕ) : TendstoUniformly
      (fun a x ↦ iteratedFDeriv ℝ m (f a) x) (fun x ↦ g m x) atTop := by
    have h := BoundedContinuousFunction.tendsto_iff_tendstoUniformly.mp (hlim m)
    simpa only [ContDiffMapSupportedIn.structureMapCLM_top_apply] using h
  have hlocal (m : ℕ) : TendstoLocallyUniformlyOn
      (fun a x ↦ iteratedFDerivWithin ℝ m (f a) univ x) (fun x ↦ g m x) atTop univ := by
    simpa only [iteratedFDerivWithin_univ] using (hraw m).tendstoLocallyUniformly.tendstoLocallyUniformlyOn
  obtain ⟨hsmooth, hderiv⟩ := ANNS.SmoothFunctions.smooth_of_locallyUniform_jet isOpen_univ
    (fun a ↦ (f a).contDiff.contDiffOn) hlocal
  have hzout (x : E) (hx : x ∉ K) : g 0 x = 0 := by
    have hzero (a : ℕ) : iteratedFDeriv ℝ 0 (f a) x = 0 := by
      ext v
      simpa only [iteratedFDeriv_zero_apply, zero_apply, Pi.zero_apply] using
        (f a).zero_on_compl hx
    exact tendsto_nhds_unique ((hraw 0).tendsto_at x) (by
      simpa only [hzero] using (tendsto_const_nhds : Tendsto (fun _ : ℕ ↦ (0 : E [×0]→L[ℝ] ℂ)) atTop (𝓝 0)))
  let F : Space K := ⟨fun x ↦ (g 0 x).curry0, contDiffOn_univ.mp hsmooth, by
    intro x hx
    simp [hzout x hx]⟩
  refine ⟨F, ?_⟩
  funext m
  apply BoundedContinuousFunction.ext
  intro x
  change ContDiffMapSupportedIn.structureMapCLM ℂ ⊤ m F x = g m x
  rw [ContDiffMapSupportedIn.structureMapCLM_top_apply]
  symm
  change g m x = iteratedFDeriv ℝ m (fun x ↦ (g 0 x).curry0) x
  simpa only [iteratedFDerivWithin_univ] using hderiv m x (mem_univ x)

/-- I.6.44: the original mathlib fixed-support smooth space is complete. -/
theorem completeSpace : CompleteSpace (Space K) :=
  (fullJet_isUniformEmbedding K).isUniformInducing.completeSpace (fullJet_range_closed K).isComplete

theorem frechet : WithSeminorms (ContDiffMapSupportedIn.seminorm ℂ E ℂ ⊤ K) ∧
    CompleteSpace (Space K) ∧ T2Space (Space K) ∧ FirstCountableTopology (Space K) := by
  have hp := ContDiffMapSupportedIn.withSeminorms ℂ E ℂ ⊤ K
  let : ∀ m : ℕ, T2Space (E [×m]→L[ℝ] ℂ) :=
    fun _ ↦ ContinuousMultilinearMap.instT2Space
  let : ∀ m : ℕ, T2Space (BoundedContinuousFunction E (E [×m]→L[ℝ] ℂ)) :=
    fun m ↦ T2Space.of_injective_continuous
      (f := fun f : BoundedContinuousFunction E (E [×m]→L[ℝ] ℂ) ↦ (f : E → E [×m]→L[ℝ] ℂ))
      DFunLike.coe_injective BoundedContinuousFunction.continuous_coe
  exact ⟨hp, completeSpace K, (fullJet_isUniformEmbedding K).isEmbedding.t2Space,
    hp.firstCountableTopology⟩

/-- The genuine inclusion for an inclusion of compact supports. -/
@[nolint unusedArguments]
def inclusion {K L : Compacts E} (_hKL : K ≤ L) : Space K →L[ℂ] Space L :=
  ContDiffMapSupportedIn.monoCLM ℂ

theorem inclusion_coe {K L : Compacts E} (hKL : K ≤ L) (f : Space K) :
    (inclusion hKL f : E → ℂ) = f := by
  simp only [inclusion, ContDiffMapSupportedIn.monoCLM_apply, le_refl, hKL, and_self, ite_true]

theorem fullJet_inclusion {K L : Compacts E} (hKL : K ≤ L) :
    (fullJet L : Space L → _) ∘ inclusion hKL = fullJet K := by
  funext f m
  apply BoundedContinuousFunction.ext
  intro x
  change ContDiffMapSupportedIn.structureMapCLM ℂ ⊤ m (inclusion hKL f) x =
    ContDiffMapSupportedIn.structureMapCLM ℂ ⊤ m f x
  rw [ContDiffMapSupportedIn.structureMapCLM_top_apply,
    ContDiffMapSupportedIn.structureMapCLM_top_apply, inclusion_coe hKL f]

theorem inclusion_isUniformEmbedding {K L : Compacts E} (hKL : K ≤ L) :
    IsUniformEmbedding (inclusion hKL) := by
  apply (fullJet_isUniformEmbedding L).of_comp_iff.mp
  rw [fullJet_inclusion]
  exact fullJet_isUniformEmbedding K

/-- I.6.44: every fixed-support inclusion is a closed embedding (strictness). -/
theorem inclusion_isClosedEmbedding {K L : Compacts E} (hKL : K ≤ L) :
    IsClosedEmbedding (inclusion hKL) := by
  let : CompleteSpace (Space K) := completeSpace K
  let : T2Space (Space L) := (frechet L).2.2.1
  exact (inclusion_isUniformEmbedding hKL).isClosedEmbedding

end ANNS.SmoothSupported
