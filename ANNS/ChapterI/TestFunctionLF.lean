module

public import ANNS.ChapterI.TestFunctionNotFrechet
public import ANNS.ChapterI.SmoothSupported

/-! # The countable locally convex limit in ANNS I.6.44

The universal property for all compact supports is reduced to any monotone
compact exhaustion that covers locally. These are actual inclusion maps
of smooth functions, with the original mathlib LF topology.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set Function Filter Topology TopologicalSpace
open scoped ContDiff Distributions

namespace ANNS.TestFunctions

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (U : Opens E)

/-- Multiplication by any fixed complex scalar is continuous in the original LF topology. -/
theorem continuous_const_smul_complex (c : ℂ) : Continuous (fun f : Space U ↦ c • f) := by
  apply (TestFunction.continuous_iff_continuous_comp (LinearMap.lsmul ℂ (Space U) c)).mpr
  intro K hKU
  exact (TestFunction.continuous_ofSupportedIn hKU).comp (continuous_const_smul c)

/-- The canonical real locally convex topology is also a complex TVS topology. -/
theorem continuousSMul_complex : ContinuousSMul ℂ (Space U) := by
  constructor
  have hc := ((Complex.continuous_re.comp continuous_fst).smul
    (continuous_snd : Continuous (Prod.snd : ℂ × Space U → Space U))).add
      ((Complex.continuous_im.comp continuous_fst).smul
        ((continuous_const_smul_complex U Complex.I).comp continuous_snd))
  apply hc.congr
  intro p
  apply TestFunction.ext
  intro x
  change p.1.re • p.2 x + p.1.im • (Complex.I * p.2 x) = p.1 * p.2 x
  rw [Complex.real_smul, Complex.real_smul, ← mul_assoc, ← add_mul, Complex.re_add_im]

/-- The canonical map from a compact-support stage into the LF space. -/
def inclusion {K : Compacts E} (hKU : (K : Set E) ⊆ U) :
    ANNS.SmoothSupported.Space K →L[ℂ] Space U := TestFunction.ofSupportedInCLM ℂ hKU

theorem inclusion_coe {K : Compacts E} (hKU : (K : Set E) ⊆ U)
    (f : ANNS.SmoothSupported.Space K) : (inclusion U hKU f : E → ℂ) = f := rfl

/-- Each global derivative is continuous into the uniform norm. -/
def jet (m : ℕ) : Space U →L[ℂ] BoundedContinuousFunction E (E [×m]→L[ℝ] ℂ) := by
  let : IsUniformAddGroup (BoundedContinuousFunction E (E [×m]→L[ℝ] ℂ)) :=
    @SeminormedAddCommGroup.to_isUniformAddGroup
      (BoundedContinuousFunction E (E [×m]→L[ℝ] ℂ)) inferInstance
  let : LocallyConvexSpace ℝ (BoundedContinuousFunction E (E [×m]→L[ℝ] ℂ)) :=
    @NormedSpace.toLocallyConvexSpace
      (BoundedContinuousFunction E (E [×m]→L[ℝ] ℂ)) inferInstance inferInstance
  exact TestFunction.limitCLM (V := BoundedContinuousFunction E (E [×m]→L[ℝ] ℂ)) ℂ
    (fun (f : Space U) ↦ ContDiffMapSupportedIn.structureMapCLM ℂ ⊤ m
      (⟨f, f.contDiff, fun _ hx ↦ image_eq_zero_of_notMem_tsupport hx⟩ :
        ANNS.SmoothSupported.Space ⟨tsupport f, f.hasCompactSupport⟩))
    (fun _ _ ↦ ContDiffMapSupportedIn.structureMapCLM ℂ ⊤ m) (by
      intro K hKU f
      apply BoundedContinuousFunction.ext
      intro x
      change ContDiffMapSupportedIn.structureMapCLM ℂ ⊤ m _ x =
        ContDiffMapSupportedIn.structureMapCLM ℂ ⊤ m f x
      rw [ContDiffMapSupportedIn.structureMapCLM_top_apply,
        ContDiffMapSupportedIn.structureMapCLM_top_apply]
      rfl)

/-- All global derivative maps are continuous out of the LF space. -/
def fullJet : Space U →L[ℂ] (∀ m : ℕ, BoundedContinuousFunction E (E [×m]→L[ℝ] ℂ)) :=
  ContinuousLinearMap.pi (jet U)

theorem fullJet_apply (f : Space U) (m : ℕ) (x : E) :
    fullJet U f m x = iteratedFDeriv ℝ m f x := by
  change ContDiffMapSupportedIn.structureMapCLM ℂ ⊤ m
    (⟨f, f.contDiff, fun _ hx ↦ image_eq_zero_of_notMem_tsupport hx⟩ :
      ANNS.SmoothSupported.Space ⟨tsupport f, f.hasCompactSupport⟩) x = _
  rw [ContDiffMapSupportedIn.structureMapCLM_top_apply]
  rfl

theorem fullJet_inclusion {K : Compacts E} (hKU : (K : Set E) ⊆ U) :
    (fullJet U : Space U → _) ∘ inclusion U hKU = ANNS.SmoothSupported.fullJet K := by
  funext f m
  apply BoundedContinuousFunction.ext
  intro x
  change fullJet U (inclusion U hKU f) m x =
    ContDiffMapSupportedIn.structureMapCLM ℂ ⊤ m f x
  rw [fullJet_apply, ContDiffMapSupportedIn.structureMapCLM_top_apply, inclusion_coe]

/-- The LF topology induces exactly the original topology on each compact-support stage. -/
theorem inclusion_isUniformEmbedding {K : Compacts E} (hKU : (K : Set E) ⊆ U) :
    IsUniformEmbedding (inclusion U hKU) := by
  let : ∀ m : ℕ, IsUniformAddGroup (BoundedContinuousFunction E (E [×m]→L[ℝ] ℂ)) :=
    fun m ↦ @SeminormedAddCommGroup.to_isUniformAddGroup
      (BoundedContinuousFunction E (E [×m]→L[ℝ] ℂ)) inferInstance
  have hc : UniformContinuous (fullJet U) := by
    apply uniformContinuous_pi.mpr
    intro m
    change UniformContinuous (jet U m)
    exact uniformContinuous_addMonoidHom_of_continuous (jet U m).continuous
  apply IsUniformEmbedding.of_comp
    (g := (fullJet U : Space U → ∀ m : ℕ, BoundedContinuousFunction E (E [×m]→L[ℝ] ℂ)))
    (inclusion U hKU).uniformContinuous
    hc
  rw [fullJet_inclusion]
  exact ANNS.SmoothSupported.fullJet_isUniformEmbedding K

theorem inclusion_isClosedEmbedding {K : Compacts E} (hKU : (K : Set E) ⊆ U) :
    IsClosedEmbedding (inclusion U hKU) := by
  let : CompleteSpace (ANNS.SmoothSupported.Space K) := ANNS.SmoothSupported.completeSpace K
  exact (inclusion_isUniformEmbedding U hKU).isClosedEmbedding

variable (K : ANNS.SmoothFunctions.CompactCover (U : Set E))

/-- The chosen exhaustion stages, as compact subsets. -/
def compactStage (j : ℕ) : Compacts E := ⟨K.sets j, K.compact j⟩

/-- The countable family of canonical maps in I.6.44. -/
def stageInclusion (j : ℕ) : ANNS.SmoothSupported.Space (compactStage U K j) →L[ℂ] Space U :=
  inclusion U (K.subset j)

/-- The locally convex universal property can be checked on the chosen countable exhaustion. -/
theorem continuous_iff_continuous_stage
    (hK : K.CoversLocally) (hm : Monotone K.sets)
    {V : Type*} [AddCommGroup V] [Module ℝ V] [Module ℂ V] [IsScalarTower ℝ ℂ V]
    [TopologicalSpace V] [IsTopologicalAddGroup V] [ContinuousSMul ℝ V]
    [LocallyConvexSpace ℝ V] (f : Space U →ₗ[ℂ] V) :
    Continuous f ↔ ∀ j, Continuous (f ∘ stageInclusion U K j) := by
  constructor
  · intro hf j
    exact hf.comp (stageInclusion U K j).continuous
  · intro hf
    apply (TestFunction.continuous_iff_continuous_comp f).mpr
    intro L hLU
    obtain ⟨j, hj⟩ := K.compact_subset_stage hK hm L.isCompact hLU
    have hc := (hf j).comp (ANNS.SmoothSupported.inclusion
      (show L ≤ compactStage U K j from hj)).continuous
    apply hc.congr
    intro g
    change f (stageInclusion U K j (ANNS.SmoothSupported.inclusion hj g)) =
      f (TestFunction.ofSupportedIn hLU g)
    apply congrArg f
    apply TestFunction.ext
    intro x
    exact congrFun (ANNS.SmoothSupported.inclusion_coe hj g) x

end ANNS.TestFunctions
