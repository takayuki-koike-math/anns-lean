module

public import ANNS.ChapterI.SmoothBundleTopology
public import Mathlib.Topology.Algebra.Module.Equiv.Submodule

/-! # Fixed-support spaces of actual bundle sections, ANNS I.8.16

Vanishing outside a prescribed set is a closed condition on genuine sections.
For a closed set this is equivalent to containment of the closed support.
The induced Fréchet topology and all support inclusions are compatible with the
canonical changes of coordinate cover.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set Function Filter Topology Bundle
open scoped ContDiff Manifold

namespace ANNS.SmoothBundle.CoordinateCover

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace M] [ChartedSpace E M]
    {r : ℕ} {B : M → Type*} [∀ x, AddCommGroup (B x)] [∀ x, Module ℂ (B x)]
    [∀ x, TopologicalSpace (B x)] [TopologicalSpace (TotalSpace (Fin r → ℂ) B)]
    [FiberBundle (Fin r → ℂ) B] [VectorBundle ℂ (Fin r → ℂ) B]
    (C : CoordinateCover (E := E) (r := r) B)

def closedSupport (f : C.compatible) : Set M := closure {x | C.glue f x ≠ 0}

def supported (K : Set M) : Submodule ℂ C.compatible where
  carrier := {f | ∀ x ∉ K, C.globalEvaluation x f = 0}
  zero_mem' := by intro x _; exact map_zero _
  add_mem' := by intro f g hf hg x hx; rw [map_add,hf x hx,hg x hx,add_zero]
  smul_mem' := by intro a f hf x hx; rw [map_smul,hf x hx,smul_zero]

instance supported_addCommGroup (K : Set M) : AddCommGroup (C.supported K) :=
  (C.supported K).addCommGroup

theorem supported_closed (K : Set M) : IsClosed (C.supported K : Set C.compatible) := by
  change IsClosed {f : C.compatible | ∀ x ∉ K,C.globalEvaluation x f=0}
  simp_rw [ofPred_forall]
  refine isClosed_iInter fun x ↦ isClosed_iInter fun _ ↦ ?_
  let : T2Space (B x) := FiberBundle.t2Space (Fin r → ℂ) B x
  exact isClosed_eq (C.globalEvaluation x).continuous continuous_const

theorem mem_supported_iff {K : Set M} (hK : IsClosed K) (f : C.compatible) :
    f ∈ C.supported K ↔ C.closedSupport f ⊆ K := by
  constructor
  · intro hf
    apply closure_minimal _ hK
    intro x hx
    by_contra hn
    exact hx (hf x hn)
  · intro hf x hx
    by_contra hn
    exact hx (hf (subset_closure hn))

instance supported_complete (K : Set M) : CompleteSpace (C.supported K) :=
  (C.supported_closed K).isComplete.completeSpace_coe

instance supported_firstCountable (K : Set M) : FirstCountableTopology (C.supported K) :=
  Topology.IsInducing.firstCountableTopology (f := (C.supported K).subtype) .subtypeVal

instance supported_uniformAddGroup (K : Set M) : IsUniformAddGroup (C.supported K) :=
  (C.supported K).toAddSubgroup.isUniformAddGroup

instance supported_continuousSMul_real (K : Set M) : ContinuousSMul ℝ (C.supported K) :=
  IsScalarTower.continuousSMul ℂ

instance supported_locallyConvex_real (K : Set M) : LocallyConvexSpace ℝ (C.supported K) :=
  .induced ((C.supported K).subtype.restrictScalars ℝ)

theorem supported_frechet (K : Set M) : CompleteSpace (C.supported K) ∧
    FirstCountableTopology (C.supported K) ∧ T2Space (C.supported K) ∧
      LocallyConvexSpace ℝ (C.supported K) := ⟨inferInstance,inferInstance,inferInstance,inferInstance⟩

def supportInclusion {K L : Set M} (hKL : K ⊆ L) : C.supported K →L[ℂ] C.supported L :=
  (C.supported K).subtypeL.codRestrict (C.supported L)
    (fun f x hx ↦ f.property x (fun h ↦ hx (hKL h)))

def supportInclusionReal {K L : Set M} (hKL : K ⊆ L) : C.supported K →L[ℝ] C.supported L where
  toFun := C.supportInclusion hKL
  map_add' := map_add _
  map_smul' _ _ := rfl
  cont := (C.supportInclusion hKL).continuous

theorem supportInclusion_isUniformEmbedding {K L : Set M} (hKL : K ⊆ L) :
    IsUniformEmbedding (C.supportInclusion hKL) := by
  exact isUniformEmbedding_set_inclusion
    (show (C.supported K : Set C.compatible) ⊆ C.supported L from
      fun _ hf x hx ↦ hf x (fun h ↦ hx (hKL h)))

theorem supportInclusion_isClosedEmbedding {K L : Set M} (hKL : K ⊆ L) :
    IsClosedEmbedding (C.supportInclusion hKL) :=
  (C.supportInclusion_isUniformEmbedding hKL).isClosedEmbedding

theorem supported_empty : Subsingleton (C.supported ∅) := by
  constructor
  intro f g
  apply Subtype.ext
  apply C.glue_injective
  funext x
  exact (f.property x (notMem_empty x)).trans (g.property x (notMem_empty x)).symm

variable [∀ x, Module ℝ (B x)] [VectorBundle ℝ (Fin r → ℂ) B]
    [ContMDiffVectorBundle ∞ (Fin r → ℂ) B 𝓘(ℝ,E)]
    (D : CoordinateCover (E := E) (r := r) B)

theorem changeCover_mem_supported (K : Set M) (f : C.compatible) :
    C.changeCover D f ∈ D.supported K ↔ f ∈ C.supported K := by
  change (∀ x ∉ K,D.glue (C.changeCover D f) x=0) ↔ ∀ x ∉ K,C.glue f x=0
  rw [C.changeCover_preserves_section D]

def supportedChangeCover (K : Set M) : C.supported K ≃L[ℂ] D.supported K :=
  (C.changeCover D).ofSubmodules (C.supported K) (D.supported K) (by
    ext f
    constructor
    · rintro ⟨g,hg,rfl⟩
      exact (C.changeCover_mem_supported D K g).mpr hg
    · intro hf
      obtain ⟨g,rfl⟩ := (C.changeCover D).surjective f
      exact ⟨g,(C.changeCover_mem_supported D K g).mp hf,rfl⟩)

end ANNS.SmoothBundle.CoordinateCover
