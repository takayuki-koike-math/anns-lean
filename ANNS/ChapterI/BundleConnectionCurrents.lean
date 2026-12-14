module

public import ANNS.ChapterI.BundleConnectionContinuity
public import ANNS.ChapterI.DistributionExtension

/-! # General bundle connections on compact tests and on currents

Locality implies preservation of closed support bounds. The actual LF universal
property proves continuity; signed strong-dual transposition is then available
for currents. The connection atlas here is on the dual coefficient bundle.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 200000
open Set Function Filter Topology Bundle
open scoped Manifold ContDiff

namespace ANNS.BundleConnection

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
    {r : ℕ} {B : M → Type*} [∀ x,NormedAddCommGroup (B x)]
    [∀ x,NormedSpace ℝ (B x)] [∀ x,NormedSpace ℂ (B x)] [∀ x,IsScalarTower ℝ ℂ (B x)]
    [TopologicalSpace (TotalSpace (Fin r → ℂ) B)] [FiberBundle (Fin r → ℂ) B]
    [VectorBundle ℂ (Fin r → ℂ) B] [VectorBundle ℝ (Fin r → ℂ) B]
    [ContMDiffVectorBundle ∞ (Fin r → ℂ) B 𝓘(ℝ,E)]
    (A : SmoothBundle.AdaptedCenters (E := E) (Fin r → ℂ) B) {p : ℕ} (Γ : Atlas A)

local instance instBundleConnectionCurrentsModelGroup :
    NormedAddCommGroup (DualFormBundle.Model (E := E) (Fin r → ℂ) (Fin p)) := inferInstance
local instance instBundleConnectionCurrentsModelComplex :
    NormedSpace ℂ (DualFormBundle.Model (E := E) (Fin r → ℂ) (Fin p)) := inferInstance
local instance instBundleConnectionCurrentsModelReal :
    NormedSpace ℝ (DualFormBundle.Model (E := E) (Fin r → ℂ) (Fin p)) := inferInstance
local instance instBundleConnectionCurrentsFiberGroup :
    ∀ x,AddCommGroup (DualFormBundle.Fiber (E := E) B (Fin p) x) := fun _ ↦ inferInstance

theorem smoothD_supported {K : Set M} (hK : IsClosed K) (f : Forms A p)
    (hf : f ∈ (A.formCover (Fin p)).supported K) :
    smoothD A Γ f ∈ (A.formCover (Fin (p+1))).supported K := by
  intro x hx
  obtain ⟨j,hj⟩ := A.modelCover.covers x
  have hx' : (A.chart j).symm (A.chart j x) ∉ K := by rwa [(A.chart j).left_inv hj]
  have heq : coordinate A ((A.formCover (Fin p)).glue f) j =ᶠ[𝓝 (A.chart j x)] 0 := by
    filter_upwards [((A.chart j).continuousAt_symm ((A.chart j).map_source hj)).eventually
      (hK.isOpen_compl.mem_nhds hx')] with y hy
    ext v z
    change ((A.formCover (Fin p)).globalEvaluation ((A.chart j).symm y) f) _ _=0
    rw [hf _ hy]
    rfl
  have hz := ConnectionForms.covariantExterior_zero_of_eventually E ((Fin r → ℂ) →L[ℂ] ℂ) p
    (Γ.matrix j) (coordinate A ((A.formCover (Fin p)).glue f) j) heq
  change (A.formCover (Fin (p+1))).glue (smoothD A Γ f) x=0
  rw [smoothD_glue,sectionD_eq_local A Γ _ (coordinate_smooth A f) j hj]
  change ((A.formCover (Fin (p+1))).trivialization j).symmₗ ℂ x
    (DualFormBundle.modelEquiv (E := E) (Fin r → ℂ) (Fin (p+1))
      (ConnectionForms.covariantExterior E _ p (Γ.matrix j)
        (coordinate A ((A.formCover (Fin p)).glue f) j) (A.chart j x)))=0
  rw [hz,map_zero,map_zero]

def supportedD (K : Set M) (hK : IsClosed K) :
    (A.formCover (Fin p)).supported K →L[ℂ] (A.formCover (Fin (p+1))).supported K :=
  ((smoothDCLM A Γ).comp ((A.formCover (Fin p)).supported K).subtypeL).codRestrict
    ((A.formCover (Fin (p+1))).supported K) (fun f ↦ smoothD_supported A Γ hK f.val f.property)

def compactCurrentD (q : ℕ) : StrongDual ℂ (Forms A (p+1)) →L[ℂ] StrongDual ℂ (Forms A p) :=
  ((-1 : ℂ)^(q+1)) • Distribution.extend (smoothDCLM A Γ)

theorem compactCurrentD_apply (q : ℕ) (T : StrongDual ℂ (Forms A (p+1))) (f : Forms A p) :
    compactCurrentD A Γ q T f=(-1 : ℂ)^(q+1)*T (smoothDCLM A Γ f) := rfl

variable [T2Space M]

def testDLM (K : CompactExhaustion M) :
    (A.formCover (Fin p)).TestSpace K →ₗ[ℂ] (A.formCover (Fin (p+1))).TestSpace K where
  toFun f := ⟨smoothD A Γ f.val,by
    obtain ⟨L,hL,hf⟩ := f.property
    exact ⟨L,hL,smoothD_supported A Γ hL.isClosed f.val hf⟩⟩
  map_add' f g := Subtype.ext ((smoothDLM A Γ).map_add f.val g.val)
  map_smul' z f := Subtype.ext ((smoothDLM A Γ).map_smul z f.val)

def testDCLM (K : CompactExhaustion M) :
    (A.formCover (Fin p)).TestSpace K →L[ℂ] (A.formCover (Fin (p+1))).TestSpace K where
  toLinearMap := testDLM A Γ K
  cont := by
    apply ((A.formCover (Fin p)).testSpace_continuous_iff K (testDLM A Γ K)).mpr
    intro n
    have h := ((A.formCover (Fin (p+1))).stageInclusion K n).continuous.comp
      (supportedD (p := p) A Γ (K n) (K.isCompact n).isClosed).continuous
    convert h using 1
    funext f
    apply Subtype.ext
    rfl

theorem testDCLM_val (K : CompactExhaustion M) (f : (A.formCover (Fin p)).TestSpace K) :
    (testDCLM A Γ K f).val=smoothDCLM A Γ f.val := rfl

theorem testD_changeExhaustion (K L : CompactExhaustion M) (f : (A.formCover (Fin p)).TestSpace K) :
    (A.formCover (Fin (p+1))).changeExhaustion K L (testDCLM A Γ K f)=
      testDCLM A Γ L ((A.formCover (Fin p)).changeExhaustion K L f) := by
  apply Subtype.ext
  rfl

def currentD (K : CompactExhaustion M) (q : ℕ) :
    StrongDual ℂ ((A.formCover (Fin (p+1))).TestSpace K) →L[ℂ]
      StrongDual ℂ ((A.formCover (Fin p)).TestSpace K) :=
  ((-1 : ℂ)^(q+1)) • Distribution.extend (testDCLM A Γ K)

theorem currentD_apply (K : CompactExhaustion M) (q : ℕ)
    (T : StrongDual ℂ ((A.formCover (Fin (p+1))).TestSpace K))
    (f : (A.formCover (Fin p)).TestSpace K) :
    currentD A Γ K q T f=(-1 : ℂ)^(q+1)*T (testDCLM A Γ K f) := rfl

end ANNS.BundleConnection
