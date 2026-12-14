module

public import ANNS.Foundations
public import ANNS.ChapterI.SmoothFunctionCompleteness
public import ANNS.ChapterI.SmoothFunctionNonNormable
public import Mathlib.Analysis.Distribution.TestFunction

/-! # ANNS Mini-Exercise I.6.45, following Appendix p. 836

The actual space of compactly supported smooth functions is a countable
union of closed proper fixed-support subspaces. The Baire argument is
applied to mathlib's actual locally convex final topology.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set Function Filter Topology TopologicalSpace Metric
open scoped ContDiff Distributions

namespace ANNS.SmoothFunctions

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {U : Set E}

omit [NormedSpace ℝ E] in
/-- Every compact subset is contained in a stage of a monotone local compact cover. -/
theorem CompactCover.compact_subset_stage (K : CompactCover U) (hK : K.CoversLocally)
    (hm : Monotone K.sets) {A : Set E} (hc : IsCompact A) (hAU : A ⊆ U) :
    ∃ j, A ⊆ K.sets j := by
  classical
  obtain ⟨s, hs⟩ := hc.elim_finite_subcover (fun j ↦ interior (K.sets j))
    (fun _ ↦ isOpen_interior) (by
      intro x hx
      obtain ⟨j, hj⟩ := hK x (hAU hx)
      exact mem_iUnion.mpr ⟨j, mem_interior_iff_mem_nhds.mpr hj⟩)
  refine ⟨s.sup id, fun x hx ↦ ?_⟩
  obtain ⟨j, hj, hmem⟩ := mem_iUnion₂.mp (hs hx)
  exact hm (Finset.le_sup (f := id) hj) (interior_subset hmem)

end ANNS.SmoothFunctions

namespace ANNS.TestFunctions

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable (U : Opens E)

abbrev Space := TestFunction U ℂ ⊤

/-- Fixed-support stages as real subspaces; the Baire argument needs only real scalar continuity. -/
def stage (A : Set E) : Submodule ℝ (Space U) where
  carrier := {f | ∀ x ∉ A, f x = 0}
  zero_mem' := by simp
  add_mem' := by intro f g hf hg x hx; simp [hf x hx, hg x hx]
  smul_mem' := by intro c f hf x hx; simp [hf x hx]

theorem stage_closed (A : Set E) : IsClosed (stage U A : Set (Space U)) := by
  change IsClosed {f : Space U | ∀ x, ∀ _ : x ∉ A, f x = 0}
  simp_rw [ofPred_forall]
  apply isClosed_iInter
  intro x
  apply isClosed_iInter
  intro _
  have hc : Continuous (fun f : Space U ↦ f x) :=
    (continuous_apply x).comp (BoundedContinuousFunction.continuous_coe.comp
      (TestFunction.toBoundedContinuousFunctionCLM ℝ).continuous)
  exact isClosed_eq hc continuous_const

variable [FiniteDimensional ℝ E] [Nontrivial E]
variable (hUn : (U : Set E).Nonempty)
include hUn

/-- A compact stage is proper: a smooth bump can be placed elsewhere in U. -/
theorem stage_ne_top {A : Set E} (hA : IsCompact A) (hAU : A ⊆ U) : stage U A ≠ ⊤ := by
  classical
  obtain ⟨x, hxU, hxA⟩ := ANNS.SmoothFunctions.exists_outside_compact U.isOpen hUn hA hAU
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (U.isOpen.mem_nhds hxU)
  let b : ContDiffBump x := ⟨r / 4, r / 2, by positivity, by linarith⟩
  let ψ : E → ℂ := fun y ↦ (b y : ℂ)
  have hsupp : tsupport ψ ⊆ closedBall x (r / 2) := by
    apply closure_minimal _ isClosed_closedBall
    intro y hy
    have hb : b y ≠ 0 := by intro hz; exact hy (by simp [ψ, hz])
    have hyb : y ∈ Function.support b := hb
    rw [b.support_eq] at hyb
    exact ball_subset_closedBall hyb
  have hsU : tsupport ψ ⊆ U := hsupp.trans ((closedBall_subset_ball (by linarith)).trans hball)
  let f : Space U := ⟨ψ, Complex.ofRealCLM.contDiff.comp b.contDiff,
    (isCompact_closedBall x (r / 2)).of_isClosed_subset (isClosed_tsupport ψ) hsupp, hsU⟩
  intro htop
  have hf : f ∈ stage U A := htop ▸ Submodule.mem_top
  have hb : b x = 1 := b.one_of_mem_closedBall (mem_closedBall_self b.rIn_pos.le)
  have hz := hf x hxA
  simp [f, ψ, hb] at hz

/-- The Baire contradiction in the Appendix, on the actual test-function space. -/
theorem not_baireSpace (K : ANNS.SmoothFunctions.CompactCover (U : Set E))
    (hK : K.CoversLocally) (hm : Monotone K.sets) : ¬ BaireSpace (Space U) := by
  intro h
  let := h
  have hcover : (⋃ j, (stage U (K.sets j) : Set (Space U))) = univ := by
    apply eq_univ_iff_forall.mpr
    intro f
    obtain ⟨j, hj⟩ := K.compact_subset_stage hK hm f.hasCompactSupport f.tsupport_subset
    refine mem_iUnion.mpr ⟨j, ?_⟩
    intro x hx
    exact image_eq_zero_of_notMem_tsupport (fun h ↦ hx (hj h))
  obtain ⟨j, hj⟩ := nonempty_interior_of_iUnion_of_closed
    (fun j ↦ stage_closed U (K.sets j)) hcover
  exact stage_ne_top U hUn (K.compact j) (K.subset j)
    ((stage U (K.sets j)).eq_top_of_nonempty_interior' hj)

/-- I.6.45: no complete metric can induce this topology. -/
theorem not_completelyMetrizable (K : ANNS.SmoothFunctions.CompactCover (U : Set E))
    (hK : K.CoversLocally) (hm : Monotone K.sets) :
    ¬ IsCompletelyMetrizableSpace (Space U) := by
  intro h
  let := h
  exact not_baireSpace U hUn K hK hm inferInstance

/-- In particular the space cannot simultaneously be complete and first-countable. -/
theorem not_complete_firstCountable (K : ANNS.SmoothFunctions.CompactCover (U : Set E))
    (hK : K.CoversLocally) (hm : Monotone K.sets) :
    ¬ (CompleteSpace (Space U) ∧ FirstCountableTopology (Space U)) := by
  rintro ⟨hc, hf⟩
  let := hc
  let := hf
  let : (uniformity (Space U)).IsCountablyGenerated := IsUniformAddGroup.uniformity_countably_generated
  exact not_baireSpace U hUn K hK hm inferInstance

end ANNS.TestFunctions
