module

public import ANNS.ChapterI.SmoothBundleSupported
public import ANNS.ChapterI.LocallyConvexFinal
public import Mathlib.Topology.Compactness.SigmaCompact

/-! # Actual compactly supported smooth bundle sections, ANNS I.8.16

The underlying vectors are genuine sections with compact support. Their topology
is the constructed locally convex final topology of the fixed-support Fréchet
spaces. The forgetful map to all smooth sections is continuous and shows that
every stage has exactly its original topology inside the limit.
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

def compactSections : Submodule ℂ C.compatible where
  carrier := {f | ∃ K : Set M, IsCompact K ∧ f ∈ C.supported K}
  zero_mem' := ⟨∅,isCompact_empty,(C.supported ∅).zero_mem⟩
  add_mem' := by
    rintro f g ⟨K,hK,hf⟩ ⟨L,hL,hg⟩
    refine ⟨K ∪ L,hK.union hL,?_⟩
    intro x hx
    rw [map_add,hf x (fun h ↦ hx (Or.inl h)),hg x (fun h ↦ hx (Or.inr h)),add_zero]
  smul_mem' := by
    rintro a f ⟨K,hK,hf⟩
    exact ⟨K,hK,(C.supported K).smul_mem a hf⟩

instance compactSections_addCommGroup : AddCommGroup C.compactSections :=
  C.compactSections.addCommGroup

theorem mem_compactSections_iff [T2Space M] (f : C.compatible) :
    f ∈ C.compactSections ↔ IsCompact (C.closedSupport f) := by
  constructor
  · rintro ⟨K,hK,hf⟩
    exact hK.of_isClosed_subset isClosed_closure ((C.mem_supported_iff hK.isClosed f).mp hf)
  · intro hf
    exact ⟨C.closedSupport f,hf,(C.mem_supported_iff isClosed_closure f).mpr Subset.rfl⟩

def stageLM (K : CompactExhaustion M) (n : ℕ) : C.supported (K n) →ₗ[ℂ] C.compactSections where
  toFun f := ⟨f.val,K n,K.isCompact n,f.property⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def stageRealLM (K : CompactExhaustion M) (n : ℕ) : C.supported (K n) →ₗ[ℝ] C.compactSections where
  toFun := C.stageLM K n
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- C∞ compactly supported sections with the actual locally convex final topology. -/
abbrev TestSpace (K : CompactExhaustion M) :=
  LocallyConvexFinal.Space (V := C.compactSections)
    (F := fun n : ℕ ↦ C.supported (K n)) (C.stageRealLM K)

def stageInclusion (K : CompactExhaustion M) (n : ℕ) :
    C.supported (K n) →L[ℂ] C.TestSpace K where
  toLinearMap := C.stageLM K n
  cont := (LocallyConvexFinal.inclusion (V := C.compactSections)
    (F := fun m : ℕ ↦ C.supported (K m)) (C.stageRealLM K) n).continuous

/-- Forgetting the compact-support condition is continuous into the C∞ Fréchet space. -/
def forget (K : CompactExhaustion M) : C.TestSpace K →L[ℂ] C.compatible where
  toLinearMap := C.compactSections.subtype
  cont := by
    apply (LocallyConvexFinal.continuous_iff _
      (show C.TestSpace K →ₗ[ℝ] C.compatible from
        {toFun := Subtype.val,map_add' := fun _ _ ↦ rfl,map_smul' := fun _ _ ↦ rfl})).mpr
    intro n
    exact (C.supported (K n)).subtypeL.continuous

theorem forget_injective (K : CompactExhaustion M) : Injective (C.forget K) := Subtype.val_injective

instance testSpace_t2 (K : CompactExhaustion M) : T2Space (C.TestSpace K) :=
  T2Space.of_injective_continuous (C.forget_injective K) (C.forget K).continuous

set_option synthInstance.maxHeartbeats 200000 in
theorem stageInclusion_isUniformEmbedding (K : CompactExhaustion M) (n : ℕ) :
    IsUniformEmbedding (C.stageInclusion K n) := by
  exact IsUniformEmbedding.of_comp
    (f := (C.stageInclusion K n : C.supported (K n) → C.TestSpace K))
    (g := (C.forget K : C.TestSpace K → C.compatible))
    (C.stageInclusion K n).uniformContinuous (C.forget K).uniformContinuous
    isUniformEmbedding_subtypeVal

theorem stageInclusion_isClosedEmbedding (K : CompactExhaustion M) (n : ℕ) :
    IsClosedEmbedding (C.stageInclusion K n) :=
  (C.stageInclusion_isUniformEmbedding K n).isClosedEmbedding

/-- Every compactly supported section belongs to a stage of every compact exhaustion. -/
theorem stage_exhaustive (K : CompactExhaustion M) (f : C.TestSpace K) :
    ∃ n, ∃ g : C.supported (K n), C.stageInclusion K n g=f := by
  obtain ⟨L,hL,hf⟩ := f.property
  obtain ⟨n,hn⟩ := K.exists_superset_of_isCompact hL
  refine ⟨n,⟨f.val,?_⟩,rfl⟩
  exact fun x hx ↦ hf x (fun h ↦ hx (hn h))

/-- The universal property for continuous linear maps out of the actual LF space. -/
theorem testSpace_continuous_iff (K : CompactExhaustion M)
    {W : Type*} [AddCommGroup W] [Module ℝ W] [Module ℂ W] [IsScalarTower ℝ ℂ W]
    [TopologicalSpace W] [IsTopologicalAddGroup W] [ContinuousSMul ℝ W] [LocallyConvexSpace ℝ W]
    (f : C.TestSpace K →ₗ[ℂ] W) :
    Continuous f ↔ ∀ n,Continuous (f ∘ C.stageInclusion K n) :=
  LocallyConvexFinal.continuous_iff _ (f.restrictScalars ℝ)

theorem testSpace_continuous_const_smul (K : CompactExhaustion M) (a : ℂ) :
    Continuous (fun f : C.TestSpace K ↦ a • f) := by
  apply (C.testSpace_continuous_iff K (W := C.TestSpace K)
    (LinearMap.lsmul ℂ (C.TestSpace K) a)).mpr
  intro n
  exact (C.stageInclusion K n).continuous.comp (continuous_const_smul a)

instance testSpace_continuousSMul_complex (K : CompactExhaustion M) :
    ContinuousSMul ℂ (C.TestSpace K) := by
  constructor
  have hc := ((Complex.continuous_re.comp continuous_fst).smul
    (continuous_snd : Continuous (Prod.snd : ℂ × C.TestSpace K → C.TestSpace K))).add
      ((Complex.continuous_im.comp continuous_fst).smul
        ((C.testSpace_continuous_const_smul K Complex.I).comp continuous_snd))
  apply hc.congr
  intro p
  apply Subtype.ext
  apply Subtype.ext
  funext j i
  apply Subtype.ext
  funext x
  change p.1.re • (p.2.val.val j i).val x +
    p.1.im • (Complex.I * (p.2.val.val j i).val x) = p.1 * (p.2.val.val j i).val x
  rw [Complex.real_smul,Complex.real_smul,← mul_assoc,← add_mul,Complex.re_add_im]

/-- I.8.16: any two compact exhaustions yield the same LF topology. -/
def changeExhaustion (K L : CompactExhaustion M) : C.TestSpace K ≃L[ℂ] C.TestSpace L where
  toLinearEquiv := LinearEquiv.refl ℂ C.compactSections
  continuous_toFun := LocallyConvexFinal.continuous_id_of_factor _ _ (by
    intro n
    obtain ⟨m,hm⟩ := L.exists_superset_of_isCompact (K.isCompact n)
    exact ⟨m,C.supportInclusionReal hm,rfl⟩)
  continuous_invFun := LocallyConvexFinal.continuous_id_of_factor _ _ (by
    intro m
    obtain ⟨n,hn⟩ := K.exists_superset_of_isCompact (L.isCompact m)
    exact ⟨n,C.supportInclusionReal hn,rfl⟩)

theorem changeExhaustion_apply (K L : CompactExhaustion M) (f : C.TestSpace K) :
    (C.changeExhaustion K L f).val = f.val := rfl

end ANNS.SmoothBundle.CoordinateCover
