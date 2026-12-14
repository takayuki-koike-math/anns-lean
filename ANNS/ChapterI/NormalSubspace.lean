module

public import ANNS.ChapterI.NormalImplicit
public import ANNS.ChapterI.SmoothBundleExact
public import ANNS.ChapterI.RegularFiberEmbedding
public import ANNS.ChapterI.LocalInverseGerms

/-! # I.8.4. The normal bundle represented by the orthogonal subspaces of the pullback -/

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

def normalSet (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F] [ChartedSpace F Y]
    (i : Y → M) : Set (Y × TangentBundle 𝓘(ℝ,E) M) :=
  {w | w.2.proj=i w.1 ∧ ∀ u, g.inner (i w.1) w.2.snd (mfderiv 𝓘(ℝ,F) 𝓘(ℝ,E) i w.1 u)=0}

def zeroSection (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F] [ChartedSpace F Y]
    (i : Y → M) (y : Y) : normalSet g F i :=
  ⟨(y,zeroVector (i y)),rfl,fun _ ↦ by simp [zeroVector]⟩

def onNormal (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F] [ChartedSpace F Y]
    (i : Y → M) (z : normalSet g F i) : M := exponential g z.val.2

def paramMap (E F : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] [ChartedSpace E M]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [ChartedSpace F Y] (i : Y → M) (p : Y) (x : F) : E :=
  chartAt E (i p) (i ((chartAt F p).symm x))

def constraint (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F] [ChartedSpace F Y]
    (i : Y → M) (p : Y) (x : F) : E →L[ℝ] Dual F :=
  (OrthogonalSplitting.transpose (fderiv ℝ (paramMap E F i p) x)).comp
    (localForm g (i p) (paramMap E F i p x))

def joint (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F] [ChartedSpace F Y]
    (i : Y → M) (p : Y) := augmented (constraint g F i p) (paramMap E F i p)
      (normal g (i p)).family.endPoint

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] [IsManifold 𝓘(ℝ,F) ∞ Y]
    [IsManifold 𝓘(ℝ,E) ∞ M] in
theorem param_center (i : Y → M) (p : Y) : paramMap E F i p (chartAt F p p)=chartAt E (i p) (i p) := by
  rw [paramMap,(chartAt F p).left_inv (mem_chart_source _ _)]

include hi in
omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] in
theorem param_smooth : ∀ᶠ x in 𝓝 (chartAt F p p),ContDiffAt ℝ ∞ (paramMap E F i p) x := by
  have hc : ContMDiff JY JM ∞ i := hi.contMDiff
  have hA := (chartAt F p).open_target.mem_nhds ((chartAt F p).map_source (mem_chart_source _ _))
  have ht : Tendsto (i ∘ (chartAt F p).symm) (𝓝 (chartAt F p p)) (𝓝 (i p)) := by
    have hu := (hc.continuous.continuousAt.comp
      ((chartAt F p).continuousAt_symm ((chartAt F p).map_source (mem_chart_source _ _)))).tendsto
    rwa [comp_apply,(chartAt F p).left_inv (mem_chart_source _ _)] at hu
  filter_upwards [hA,ht.eventually ((chartAt E (i p)).open_source.mem_nhds (mem_chart_source _ _))]
    with x hx hx'
  have h₁ := (contMDiffOn_chart_symm (I:=JY) (x:=p) (n:=∞)).contMDiffAt
    ((chartAt F p).open_target.mem_nhds hx)
  have h₂ := (contMDiffOn_chart (I:=JM) (x:=i p) (n:=∞)).contMDiffAt
    ((chartAt E (i p)).open_source.mem_nhds hx')
  exact (h₂.comp x ((hc _).comp x h₁)).contDiffAt

end ANNS.NormalTube
