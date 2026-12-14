module

public import ANNS.ChapterI.NormalParamDerivative

/-! # I.8.4. The zero constraint is exactly orthogonality of the native vector -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
open Set Function TopologicalSpace Filter Topology
open scoped ContDiff Manifold

namespace ANNS.NormalTube

open Bundle NormalGeometry
set_option synthInstance.maxHeartbeats 500000
set_option synthInstance.maxSize 65536
variable {F E : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
variable [FiniteDimensional ℝ F] [FiniteDimensional ℝ E]
    {Y M : Type*} [TopologicalSpace Y] [ChartedSpace F Y] [IsManifold 𝓘(ℝ,F) ∞ Y]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]

local notation "JY" => 𝓘(ℝ,F)
local notation "JM" => 𝓘(ℝ,E)
local notation "JT" => (ModelWithCorners.prod 𝓘(ℝ,E) 𝓘(ℝ,E))
local notation "TM" => TangentBundle 𝓘(ℝ,E) M
local notation "TC" => chartAt (ModelProd E E)

variable (g : NativeMetric E M) {i : Y → M}
    (hi : Manifold.IsSmoothEmbedding 𝓘(ℝ,F) 𝓘(ℝ,E) ∞ i) (p : Y)

open ChartTangentMaps IsManifold

def decode (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F] [ChartedSpace F Y]
    (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] [ChartedSpace E M]
    [IsManifold 𝓘(ℝ,E) ∞ M] (i : Y → M) (p : Y) (z : F × E) :
    Y × TangentBundle 𝓘(ℝ,E) M :=
  ((chartAt F p).symm z.1,chartBack (zeroVector (i p)) (paramMap E F i p z.1,z.2))

omit [FiniteDimensional ℝ F] [FiniteDimensional ℝ E]

theorem back_vector (m : M) {x : E} (hx : x ∈ (chartAt E m).target) (v : E) :
    (chartBack (zeroVector m) (x,v)).snd=inverseTangent (chartAt E m) x v := by
  rw [inverse_eq_symmL m hx,(trivializationAt E (TangentSpace JM) m).symmL_apply
    (R:=ℝ) ((chartAt E m).map_target hx)]
  have he := (trivializationAt E (TangentSpace JM) m).mk_symm ((chartAt E m).map_target hx) v
  exact (congrArg (fun z : TM ↦ (show E from z.snd)) he).symm

include hi in
theorem constraint_iff {x : F} (hx : x ∈ (chartAt F p).target)
    (hy : i ((chartAt F p).symm x) ∈ (chartAt E (i p)).source)
    (hs : ContDiffAt ℝ ∞ (paramMap E F i p) x) (v : E) :
    decode F E i p (x,v) ∈ normalSet g F i ↔ constraint g F i p x v=0 := by
  let m := i p
  let y := (chartAt F p).symm x
  let w := paramMap E F i p x
  let z := chartBack (zeroVector m) (w,v)
  have hh : (chartAt E m).symm w=i y := (chartAt E m).left_inv hy
  have he (u : F) : constraint g F i p x v u=
      g.inner (i y) z.snd (mfderiv JY JM i y (inverseTangent (chartAt F p) x u)) := by
    change g.inner ((chartAt E m).symm w) (inverseTangent (chartAt E m) w v)
      (inverseTangent (chartAt E m) w (fderiv ℝ (paramMap E F i p) x u))=_
    exact metric_congr g hh _ _ _ _ (back_vector m ((chartAt E m).map_source hy) v).symm
      (param_derivative hi p hx hy hs u)
  change (z.proj=i y ∧ ∀ u, g.inner (i y) z.snd (mfderiv JY JM i y u)=0) ↔ _
  constructor
  · intro hz
    apply ContinuousLinearMap.ext
    intro u
    rw [he,hz.2,zero_apply]
  · intro hv
    refine ⟨hh,fun u ↦ ?_⟩
    obtain ⟨u,rfl⟩ := (inverseTangentEquiv (chartAt F p) (chart_mem_maximalAtlas p) hx).surjective u
    exact (he u).symm.trans (congrArg (fun L ↦ L u) hv)

include hi in
theorem constraint_injective :
    Injective ((constraint g F i p (chartAt F p p)).comp
      (fderiv ℝ (paramMap E F i p) (chartAt F p p))) := by
  apply (LinearMap.ker_eq_bot (f:=((constraint g F i p (chartAt F p p)).comp
    (fderiv ℝ (paramMap E F i p) (chartAt F p p))).toLinearMap)).mp
  apply LinearMap.ker_eq_bot'.mpr
  let x := chartAt F p p
  let A := fderiv ℝ (paramMap E F i p) x
  intro u hu
  have hm : paramMap E F i p x ∈ (chartAt E (i p)).target :=
    (chartAt E (i p)).map_source (param_regular hi p).self_of_nhds.2.1
  by_contra hn
  have hne : A u ≠ 0 := by
    intro ha
    apply hn
    apply param_injective hi p
    rw [map_zero];exact ha
  have hp := (coordinateMetric g (i p)).positive _ hm _ hne
  have he : localForm g (i p) (paramMap E F i p x) (A u) (A u)=0 :=
    congrArg (fun l : Dual F ↦ l u) hu
  exact hp.ne' he

end ANNS.NormalTube
