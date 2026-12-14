module

public import ANNS.ChapterI.StrictLFNeighborhoods
public import Mathlib.Analysis.Distribution.TestFunction

/-! # Constructed locally convex final topologies

This generalizes mathlib's construction for test functions to any family of
linear stage maps. The topology is explicitly constructed, its universal
property is proved, and cofinal families give the same topology. These are
definitions and proofs, rather than an assumed inductive-limit property.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set Function Filter Topology TopologicalSpace

namespace ANNS.LocallyConvexFinal

variable {ι : Type*} {V : Type*} [AddCommGroup V] [Module ℝ V]
    {F : ι → Type*} [∀ j, AddCommGroup (F j)] [∀ j, Module ℝ (F j)]
    [∀ j, TopologicalSpace (F j)] (i : ∀ j, F j →ₗ[ℝ] V)

@[nolint unusedArguments]
def Space (_i : ∀ j, F j →ₗ[ℝ] V) := V

instance : AddCommGroup (Space i) := inferInstanceAs (AddCommGroup V)
instance {𝕜 : Type*} [Semiring 𝕜] [Module 𝕜 V] : Module 𝕜 (Space i) :=
  inferInstanceAs (Module 𝕜 V)

instance [Module ℂ V] [IsScalarTower ℝ ℂ V] : IsScalarTower ℝ ℂ (Space i) :=
  inferInstanceAs (IsScalarTower ℝ ℂ V)

def stage (j : ι) : F j →ₗ[ℝ] Space i := i j

@[instance_reducible]
def originalTop : TopologicalSpace (Space i) :=
  ⨆ j, coinduced (stage i j) inferInstance

instance topologicalSpace : TopologicalSpace (Space i) :=
  sInf {t : TopologicalSpace (Space i) | originalTop i ≤ t ∧
    @IsTopologicalAddGroup (Space i) t _ ∧
    @ContinuousSMul ℝ (Space i) _ _ t ∧
    @LocallyConvexSpace ℝ (Space i) _ _ _ _ t}

instance : IsTopologicalAddGroup (Space i) :=
  isTopologicalAddGroup_sInf fun _ ⟨_,ht,_,_⟩ ↦ ht

instance : UniformSpace (Space i) := IsTopologicalAddGroup.rightUniformSpace (Space i)

instance : IsUniformAddGroup (Space i) := isUniformAddGroup_of_addCommGroup

instance : ContinuousSMul ℝ (Space i) :=
  continuousSMul_sInf fun _ ⟨_,_,ht,_⟩ ↦ ht

instance : LocallyConvexSpace ℝ (Space i) := .sInf fun _ ⟨_,_,_,ht⟩ ↦ ht

theorem originalTop_le : originalTop i ≤ topologicalSpace i :=
  le_sInf fun _ ⟨ht,_⟩ ↦ ht

theorem topologicalSpace_le_iff {t : TopologicalSpace (Space i)}
    [@IsTopologicalAddGroup _ t _] [@ContinuousSMul ℝ _ _ _ t]
    [@LocallyConvexSpace ℝ _ _ _ _ _ t] :
    topologicalSpace i ≤ t ↔ originalTop i ≤ t :=
  ⟨le_trans (originalTop_le i),fun h ↦ sInf_le ⟨h,inferInstance,inferInstance,inferInstance⟩⟩

def inclusion (j : ι) : F j →L[ℝ] Space i where
  toLinearMap := stage i j
  cont := by
    rw [continuous_iff_coinduced_le]
    exact (le_iSup (fun k ↦ coinduced (stage i k) inferInstance) j).trans (originalTop_le i)

/-- The genuine locally convex final topology has the expected universal property. -/
theorem continuous_iff {W : Type*} [AddCommGroup W] [Module ℝ W]
    [t : TopologicalSpace W] [IsTopologicalAddGroup W] [ContinuousSMul ℝ W]
    [LocallyConvexSpace ℝ W] (f : Space i →ₗ[ℝ] W) :
    Continuous f ↔ ∀ j, Continuous (f ∘ stage i j) := by
  rw [continuous_iff_le_induced]
  let : @IsTopologicalAddGroup _ (induced f t) _ := isTopologicalAddGroup_induced f
  let : @ContinuousSMul ℝ _ _ _ (induced f t) := continuousSMul_induced f
  let : @LocallyConvexSpace ℝ _ _ _ _ _ (induced f t) := .induced f
  rw [topologicalSpace_le_iff,originalTop,iSup_le_iff]
  constructor
  · intro h a
    exact continuous_coinduced_dom.mp (continuous_iff_le_induced.mpr (h a))
  · intro h a
    exact continuous_iff_le_induced.mp (continuous_coinduced_dom.mpr (h a))

variable {κ : Type*} {G : κ → Type*} [∀ k, AddCommGroup (G k)] [∀ k, Module ℝ (G k)]
    [∀ k, TopologicalSpace (G k)] (j : ∀ k, G k →ₗ[ℝ] V)

/-- Continuous stage factorizations induce the identity between the final-topology copies. -/
theorem continuous_id_of_factor
    (h : ∀ a, ∃ b, ∃ T : F a →L[ℝ] G b, (j b).comp T.toLinearMap = i a) :
    Continuous (show Space i → Space j from id) := by
  apply (continuous_iff i (show Space i →ₗ[ℝ] Space j from LinearMap.id)).mpr
  intro a
  obtain ⟨b,T,hT⟩ := h a
  convert (inclusion j b).continuous.comp T.continuous using 1
  funext x
  exact (LinearMap.congr_fun hT x).symm

/-- Cofinal families yield a canonical continuous linear identity. -/
def cofinalEquiv
    (hij : ∀ a, ∃ b, ∃ T : F a →L[ℝ] G b, (j b).comp T.toLinearMap = i a)
    (hji : ∀ b, ∃ a, ∃ T : G b →L[ℝ] F a, (i a).comp T.toLinearMap = j b) :
    Space i ≃L[ℝ] Space j where
  toLinearEquiv := LinearEquiv.refl ℝ V
  continuous_toFun := continuous_id_of_factor i j hij
  continuous_invFun := continuous_id_of_factor j i hji

end ANNS.LocallyConvexFinal
