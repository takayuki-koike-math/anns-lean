module

public import ANNS.Foundations
public import Mathlib.Analysis.LocallyConvex.WithSeminorms

/-! # ANNS I.6.41: actual smooth functions and compact derivative seminorms

Functions on U are represented by their zero extension outside U. No
regularity is imposed at the boundary. The seminorms are the uniform norms
of real iterated Fréchet derivatives on the chosen compact sets. The
comparison with ordered coordinate-direction seminorms, completeness,
and the Montel assertion are proved in the companion modules. Identifying
the ordered words with ANNS's canonical multiindex partials remains separate.
-/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open Set Function Topology
open scoped Topology ContDiff

namespace ANNS.SmoothFunctions

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A countable compact cover inside U; an ANNS compact exhaustion supplies this data. -/
structure CompactCover (U : Set E) where
  sets : ℕ → Set E
  compact : ∀ j, IsCompact (sets j)
  subset : ∀ j, sets j ⊆ U
  covers : ∀ x ∈ U, ∃ j, x ∈ sets j

instance {U : Set E} (K : CompactCover U) (j : ℕ) : CompactSpace (K.sets j) :=
  isCompact_iff_compactSpace.mp (K.compact j)

/-- Zero extensions of C∞ complex-valued functions on U, with no boundary condition. -/
def smoothSubmodule (U : Set E) : Submodule ℂ (E → ℂ) where
  carrier := {f | ContDiffOn ℝ ∞ f U ∧ ∀ x ∉ U, f x = 0}
  zero_mem' := ⟨contDiffOn_const, fun _ _ ↦ rfl⟩
  add_mem' := fun hf hg ↦ ⟨hf.1.add hg.1, fun x hx ↦ by simp [hf.2 x hx, hg.2 x hx]⟩
  smul_mem' := fun c f hf ↦ ⟨hf.1.const_smul c, fun x hx ↦ by simp [hf.2 x hx]⟩

abbrev Functions (U : Set E) := smoothSubmodule U

/-- The real derivative of order m as a complex-linear function of f. -/
def jetLinearMap {U : Set E} (hU : IsOpen U) (K : CompactCover U) (j m : ℕ) :
    Functions U →ₗ[ℂ] C(K.sets j, E [×m]→L[ℝ] ℂ) where
  toFun f := ⟨fun x ↦ iteratedFDerivWithin ℝ m f.val U x.val,
    (f.property.1.continuousOn_iteratedFDerivWithin (by simp) hU.uniqueDiffOn).comp_continuous
      continuous_subtypeVal (fun x ↦ K.subset j x.property)⟩
  map_add' f g := by
    apply ContinuousMap.ext
    intro x
    exact iteratedFDerivWithin_add_apply ((f.property.1 x.val (K.subset j x.property)).of_le (by simp))
      ((g.property.1 x.val (K.subset j x.property)).of_le (by simp)) hU.uniqueDiffOn (K.subset j x.property)
  map_smul' c f := by
    apply ContinuousMap.ext
    intro x
    exact iteratedFDerivWithin_const_smul_apply
      ((f.property.1 x.val (K.subset j x.property)).of_le (by simp)) hU.uniqueDiffOn (K.subset j x.property)

/-- The compact derivative seminorm, using the operator norm of the mth derivative. -/
def seminorm {U : Set E} (hU : IsOpen U) (K : CompactCover U) (i : ℕ × ℕ) :
    Seminorm ℂ (Functions U) :=
  (normSeminorm ℂ C(K.sets i.1, E [×i.2]→L[ℝ] ℂ)).comp (jetLinearMap hU K i.1 i.2)

theorem seminorm_eq {U : Set E} (hU : IsOpen U) (K : CompactCover U)
    (i : ℕ × ℕ) (f : Functions U) :
    seminorm hU K i f = ‖jetLinearMap hU K i.1 i.2 f‖ := rfl

theorem norm_jet_le_seminorm {U : Set E} (hU : IsOpen U) (K : CompactCover U)
    (j m : ℕ) (f : Functions U) {x : E} (hx : x ∈ K.sets j) :
    ‖iteratedFDerivWithin ℝ m f.val U x‖ ≤ seminorm hU K (j, m) f :=
  (jetLinearMap hU K j m f).norm_coe_le_norm ⟨x, hx⟩

/-- The topology of uniform convergence of every derivative on each compact set. -/
@[nolint unusedArguments]
def Space {U : Set E} (_hU : IsOpen U) (_K : CompactCover U) := Functions U

/-- The empty-domain case in I.6.41: there is only the zero function. -/
theorem empty_subsingleton : Subsingleton (Functions (∅ : Set E)) := by
  constructor
  intro f g
  apply Subtype.ext
  funext x
  exact (f.property.2 x (notMem_empty x)).trans (g.property.2 x (notMem_empty x)).symm

instance {U : Set E} (hU : IsOpen U) (K : CompactCover U) : AddCommGroup (Space hU K) :=
  inferInstanceAs (AddCommGroup (Functions U))
instance {U : Set E} (hU : IsOpen U) (K : CompactCover U) : Module ℂ (Space hU K) :=
  inferInstanceAs (Module ℂ (Functions U))
instance {U : Set E} (hU : IsOpen U) (K : CompactCover U) : TopologicalSpace (Space hU K) :=
  (SeminormFamily.moduleFilterBasis (seminorm hU K)).topology

theorem withSeminorms {U : Set E} (hU : IsOpen U) (K : CompactCover U) :
    WithSeminorms (show (ℕ × ℕ) → Seminorm ℂ (Space hU K) from seminorm hU K) := ⟨rfl⟩

instance {U : Set E} (hU : IsOpen U) (K : CompactCover U) : IsTopologicalAddGroup (Space hU K) :=
  (withSeminorms hU K).isTopologicalAddGroup
instance {U : Set E} (hU : IsOpen U) (K : CompactCover U) : ContinuousSMul ℂ (Space hU K) :=
  (withSeminorms hU K).continuousSMul
instance {U : Set E} (hU : IsOpen U) (K : CompactCover U) : PolynormableSpace ℂ (Space hU K) :=
  (withSeminorms hU K).toPolynormableSpace
instance {U : Set E} (hU : IsOpen U) (K : CompactCover U) : FirstCountableTopology (Space hU K) :=
  (withSeminorms hU K).firstCountableTopology

/-- Order-zero seminorms already separate actual functions on U. -/
theorem seminorms_separate {U : Set E} (hU : IsOpen U) (K : CompactCover U)
    (f : Functions U) (hf : f ≠ 0) : ∃ i, seminorm hU K i f ≠ 0 := by
  by_contra! h
  apply hf
  apply Subtype.ext
  funext x
  by_cases hx : x ∈ U
  · obtain ⟨j, hj⟩ := K.covers x hx
    have hb := norm_jet_le_seminorm hU K j 0 f hj
    rw [h (j, 0), norm_iteratedFDerivWithin_zero] at hb
    exact norm_le_zero_iff.mp hb
  · exact f.property.2 x hx

instance {U : Set E} (hU : IsOpen U) (K : CompactCover U) : T1Space (Space hU K) :=
  (withSeminorms hU K).T1_of_separating (seminorms_separate hU K)
instance {U : Set E} (hU : IsOpen U) (K : CompactCover U) : T2Space (Space hU K) := inferInstance

/-- The actual smooth-function topology constructed above is metrizable. -/
theorem metrizable {U : Set E} (hU : IsOpen U) (K : CompactCover U) :
    TopologicalSpace.MetrizableSpace (Space hU K) := by
  let : UniformSpace (Space hU K) := IsTopologicalAddGroup.rightUniformSpace (Space hU K)
  let : IsUniformAddGroup (Space hU K) := isUniformAddGroup_of_addCommGroup
  let : (uniformity (Space hU K)).IsCountablyGenerated :=
    IsUniformAddGroup.uniformity_countably_generated
  infer_instance

end ANNS.SmoothFunctions
