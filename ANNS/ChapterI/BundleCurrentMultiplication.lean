module

public import ANNS.ChapterI.BundleSmoothMultiplication
public import ANNS.ChapterI.DistributionExtension

/-! # I.8.22: multiplication of genuine currents by smooth functions

Multiplication preserves each compact support stage. Its continuity on the
actual LF test space follows from that universal property. Strong-dual
transposition gives (aT)(η)=T(aη), including the module identities.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1400000
open Set Function Filter Topology Bundle TopologicalSpace
open scoped ContDiff Manifold

namespace ANNS.SmoothBundle.CoordinateCover

local instance : ContMDiffMul 𝓘(ℝ,ℂ) ∞ ℂ where
  contMDiff_mul := by
    exact (show ContDiff ℝ ∞ (fun z : ℂ × ℂ ↦ z.1*z.2) from
      contDiff_fst.mul contDiff_snd).comp_contMDiff (contMDiff_fst.prodMk_space contMDiff_snd)

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace M] [ChartedSpace E M]
    {r : ℕ} {B : M → Type*} [∀ x,AddCommGroup (B x)] [∀ x,Module ℂ (B x)]
    [∀ x,TopologicalSpace (B x)] [TopologicalSpace (TotalSpace (Fin r → ℂ) B)]
    [FiberBundle (Fin r → ℂ) B] [VectorBundle ℂ (Fin r → ℂ) B]
    (C : CoordinateCover (E := E) (r := r) B)
    (a : M → ℂ) (ha : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,ℂ) ∞ a)

def supportedMultiply (L : Set M) : C.supported L →L[ℂ] C.supported L :=
  ((C.smoothMultiply a ha).comp (C.supported L).subtypeL).codRestrict (C.supported L)
    (fun f ↦ C.smoothMultiply_supported a ha f.val f.property)

variable [T2Space M]

def testMultiplyLM (K : CompactExhaustion M) : C.TestSpace K →ₗ[ℂ] C.TestSpace K where
  toFun f := ⟨C.smoothMultiply a ha f.val,by
    obtain ⟨L,hL,hf⟩ := f.property
    exact ⟨L,hL,C.smoothMultiply_supported a ha f.val hf⟩⟩
  map_add' f g := Subtype.ext ((C.smoothMultiply a ha).map_add f.val g.val)
  map_smul' z f := Subtype.ext ((C.smoothMultiply a ha).map_smul z f.val)

def testMultiply (K : CompactExhaustion M) : C.TestSpace K →L[ℂ] C.TestSpace K where
  toLinearMap := C.testMultiplyLM a ha K
  cont := by
    apply (C.testSpace_continuous_iff K (C.testMultiplyLM a ha K)).mpr
    intro n
    have h := (C.stageInclusion K n).continuous.comp (C.supportedMultiply a ha (K n)).continuous
    convert h using 1
    funext f
    apply Subtype.ext
    rfl

omit [T2Space M] in
theorem testMultiply_glue (K : CompactExhaustion M) (f : C.TestSpace K) (x : M) :
    C.glue (C.testMultiply a ha K f).val x=a x • C.glue f.val x :=
  C.smoothMultiply_glue a ha f.val x

def currentMultiply (K : CompactExhaustion M) :
    StrongDual ℂ (C.TestSpace K) →L[ℂ] StrongDual ℂ (C.TestSpace K) :=
  Distribution.extend (C.testMultiply a ha K)

omit [T2Space M] in
theorem currentMultiply_apply (K : CompactExhaustion M)
    (T : StrongDual ℂ (C.TestSpace K)) (f : C.TestSpace K) :
    C.currentMultiply a ha K T f=T (C.testMultiply a ha K f) := rfl

omit [T2Space M] in
theorem currentMultiply_mul (b : M → ℂ) (hb : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,ℂ) ∞ b)
    (K : CompactExhaustion M) (T : StrongDual ℂ (C.TestSpace K)) :
    C.currentMultiply (a*b) (ha.mul hb) K T=
      C.currentMultiply a ha K (C.currentMultiply b hb K T) := by
  apply ContinuousLinearMap.ext
  intro f
  simp only [currentMultiply_apply]
  apply congrArg T
  apply Subtype.ext
  apply C.glue_injective
  funext x
  rw [C.testMultiply_glue,C.testMultiply_glue,C.testMultiply_glue]
  simp only [Pi.mul_apply,smul_smul,mul_comm]

omit a ha [T2Space M] in
theorem currentMultiply_one (K : CompactExhaustion M) (T : StrongDual ℂ (C.TestSpace K)) :
    C.currentMultiply (fun _ ↦ 1) contMDiff_const K T=T := by
  apply ContinuousLinearMap.ext
  intro f
  rw [currentMultiply_apply]
  apply congrArg T
  apply Subtype.ext
  apply C.glue_injective
  funext x
  rw [C.testMultiply_glue,one_smul]

omit [T2Space M] in
theorem testMultiply_changeExhaustion (K L : CompactExhaustion M) (f : C.TestSpace K) :
    C.changeExhaustion K L (C.testMultiply a ha K f)=
      C.testMultiply a ha L (C.changeExhaustion K L f) := by
  apply Subtype.ext
  rfl

end ANNS.SmoothBundle.CoordinateCover
