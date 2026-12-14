module

public import ANNS.Foundations
public import Mathlib.Analysis.LocallyConvex.WithSeminorms

/-! # ANNS I.6.42–43: closed subspaces, countable products and projective limits

The defining countable seminorms are explicit. Completeness uses the actual
inherited uniform structures. The projective limit is the space of compatible
sequences, proved closed in the full product.
-/

@[expose] public section
noncomputable section

open Set Function Topology

namespace ANNS.Frechet

variable {E : Type*} [AddCommGroup E] [Module ℂ E] [UniformSpace E]

/-- I.6.42(iii), closed-subspace part, retaining the explicit defining seminorms. -/
theorem closed_subspace [CompleteSpace E] [T2Space E] [IsUniformAddGroup E]
    {p : ℕ → Seminorm ℂ E} (hp : WithSeminorms p)
    (S : Submodule ℂ E) (hS : IsClosed (S : Set E)) :
    WithSeminorms (SeminormFamily.comp p S.subtype) ∧ CompleteSpace S ∧ T2Space S ∧
      FirstCountableTopology S ∧ IsUniformAddGroup S := by
  have hps : WithSeminorms (SeminormFamily.comp p S.subtype) :=
    Topology.IsInducing.subtypeVal.withSeminorms (f := S.subtype) hp
  exact ⟨hps, hS.isComplete.completeSpace_coe, inferInstance, hps.firstCountableTopology,
    S.toAddSubgroup.isUniformAddGroup⟩

section Products

variable {F : ℕ → Type*} [∀ j, AddCommGroup (F j)] [∀ j, Module ℂ (F j)]
  [∀ j, UniformSpace (F j)]

/-- The actual seminorm family on a countable product: one coordinate and one seminorm. -/
def productSeminorms (p : ∀ j, ℕ → Seminorm ℂ (F j)) :
    (Σ _ : ℕ, ℕ) → Seminorm ℂ (∀ j, F j) :=
  SeminormFamily.sigma (fun j ↦ SeminormFamily.comp (p j) (LinearMap.proj j))

/-- I.6.42(iv): countable products are complete, Hausdorff and countably seminormed. -/
theorem countable_product [∀ j, CompleteSpace (F j)] [∀ j, T2Space (F j)]
    [∀ j, IsUniformAddGroup (F j)]
    {p : ∀ j, ℕ → Seminorm ℂ (F j)} (hp : ∀ j, WithSeminorms (p j)) :
    WithSeminorms (productSeminorms p) ∧ CompleteSpace (∀ j, F j) ∧
      T2Space (∀ j, F j) ∧ FirstCountableTopology (∀ j, F j) ∧ IsUniformAddGroup (∀ j, F j) := by
  have hpp : WithSeminorms (productSeminorms p) := withSeminorms_pi hp
  exact ⟨hpp, inferInstance, inferInstance, hpp.firstCountableTopology, inferInstance⟩

/-- The projective limit consists of actual compatible sequences. -/
def projectiveLimit (π : ∀ j, F (j + 1) →L[ℂ] F j) : Submodule ℂ (∀ j, F j) where
  carrier := {x | ∀ j, π j (x (j + 1)) = x j}
  zero_mem' := by simp
  add_mem' := by intro x y hx hy j; simp only [Pi.add_apply, map_add, hx j, hy j]
  smul_mem' := by intro c x hx j; simp only [Pi.smul_apply, map_smul, hx j]

@[simp] theorem mem_projectiveLimit (π : ∀ j, F (j + 1) →L[ℂ] F j) (x : ∀ j, F j) :
    x ∈ projectiveLimit π ↔ ∀ j, π j (x (j + 1)) = x j := Iff.rfl

theorem projectiveLimit_closed [∀ j, T2Space (F j)] (π : ∀ j, F (j + 1) →L[ℂ] F j) :
    IsClosed (projectiveLimit π : Set (∀ j, F j)) := by
  change IsClosed {x : ∀ j, F j | ∀ j, π j (x (j + 1)) = x j}
  simp_rw [ofPred_forall]
  exact isClosed_iInter fun j ↦ isClosed_eq ((π j).continuous.comp (continuous_apply (j + 1)))
    (continuous_apply j)

/-- Coordinate projections are continuous linear maps from the actual limit. -/
def projection (π : ∀ j, F (j + 1) →L[ℂ] F j) (j : ℕ) : projectiveLimit π →L[ℂ] F j :=
  (ContinuousLinearMap.proj j).comp (projectiveLimit π).subtypeL

@[simp] theorem projection_apply (π : ∀ j, F (j + 1) →L[ℂ] F j) (j : ℕ)
    (x : projectiveLimit π) : projection π j x = x.val j := rfl

/-- The limit topology is the weakest making every canonical projection continuous. -/
theorem continuous_into_projectiveLimit_iff {X : Type*} [TopologicalSpace X]
    (π : ∀ j, F (j + 1) →L[ℂ] F j) (f : X → projectiveLimit π) :
    Continuous f ↔ ∀ j, Continuous (fun x ↦ projection π j (f x)) := by
  rw [continuous_induced_rng]
  exact continuous_pi_iff

/-- I.6.43: the projective limit of Fréchet spaces is Fréchet, with its defining family. -/
theorem projectiveLimit_frechet [∀ j, CompleteSpace (F j)] [∀ j, T2Space (F j)]
    [∀ j, IsUniformAddGroup (F j)]
    {p : ∀ j, ℕ → Seminorm ℂ (F j)} (hp : ∀ j, WithSeminorms (p j))
    (π : ∀ j, F (j + 1) →L[ℂ] F j) :
    WithSeminorms (SeminormFamily.comp (productSeminorms p) (projectiveLimit π).subtype) ∧
      CompleteSpace (projectiveLimit π) ∧ T2Space (projectiveLimit π) ∧
      FirstCountableTopology (projectiveLimit π) ∧ IsUniformAddGroup (projectiveLimit π) := by
  have hs : WithSeminorms (SeminormFamily.comp (productSeminorms p) (projectiveLimit π).subtype) :=
    Topology.IsInducing.subtypeVal.withSeminorms
      (f := (projectiveLimit π).subtype) (withSeminorms_pi hp)
  exact ⟨hs, (projectiveLimit_closed π).isComplete.completeSpace_coe,
    inferInstance, hs.firstCountableTopology, (projectiveLimit π).toAddSubgroup.isUniformAddGroup⟩

end Products
end ANNS.Frechet
