module

public import ANNS.ChapterI.MetricCoordinateChange
public import ANNS.ChapterI.ChartTangentMaps
public import Mathlib.Geometry.Manifold.VectorBundle.Riemannian

/-! # I.8.3–6. Pulling an actual smooth Riemannian metric through tangent charts -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
open Set Function TopologicalSpace Filter Topology
open scoped ContDiff Manifold

namespace ANNS.NormalGeometry

open Bundle IsManifold
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 65536

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]

local notation "MI" => 𝓘(ℝ,E)
local notation "TM" => TangentBundle MI M
local notation "TI" => (ModelWithCorners.prod 𝓘(ℝ,E) 𝓘(ℝ,E))
local notation "TC" => chartAt (ModelProd E E)
abbrev NativeMetric (E M : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M] :=
  ContMDiffRiemannianMetric 𝓘(ℝ,E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ,E) x)



open ChartTangentMaps

variable (g : NativeMetric E M) (p : M)

def localForm (y : E) : Form E :=
  (g.inner ((chartAt E p).symm y)).bilinearComp
    (inverseTangent (chartAt E p) y) (inverseTangent (chartAt E p) y)

theorem inverse_eq_symmL {y : E} (hy : y ∈ (chartAt E p).target) :
    inverseTangent (chartAt E p) y=
      (trivializationAt E (TangentSpace MI) p).symmL ℝ ((chartAt E p).symm y) := by
  have h := TangentBundle.symmL_trivializationAt (I:=MI) ((chartAt E p).map_target hy)
  simp only [mfld_simps,mfderivWithin_univ] at h
  rw [(chartAt E p).right_inv hy] at h
  exact h.symm

theorem localForm_smooth : ContDiffOn ℝ ∞ (localForm g p) (chartAt E p).target := by
  let L := trivializationAt (E →L[ℝ] E →L[ℝ] ℝ)
    (fun x : M ↦ TangentSpace MI x →L[ℝ] TangentSpace MI x →L[ℝ] Trivial M ℝ x) p
  have hl := (L.contMDiffOn_section_baseSet_iff (IB:=MI) (B:=M) (F:=Form E) (E:=fun x : M ↦ TangentSpace MI x →L[ℝ] TangentSpace MI x →L[ℝ] Trivial M ℝ x) (s:=g.inner)).mp g.contMDiff.contMDiffOn
  have hm : MapsTo (chartAt E p).symm (chartAt E p).target L.baseSet := by
    intro y hy
    have hx := (chartAt E p).map_target hy
    exact ⟨hx,hx,mem_univ _⟩
  have hc := (hl.comp (contMDiffOn_chart_symm (I:=MI) (x:=p)) hm).contDiffOn
  apply hc.congr
  intro y hy
  have hx := (chartAt E p).map_target hy
  ext v w
  simp only [comp_apply,L,hom_trivializationAt_apply]
  rw [inCoordinates_apply_eq₂ hx hx (mem_univ _)]
  simp only [Trivial.fiberBundle_trivializationAt',Trivial.linearMapAt_trivialization,
    LinearMap.id_apply,localForm,ContinuousLinearMap.bilinearComp_apply,inverse_eq_symmL p hy]
  simp only [(trivializationAt E (TangentSpace MI) p).symmL_apply (R:=ℝ) hx]

def coordinateMetric : MetricData E where
  domain := (chartAt E p).target
  isOpen := (chartAt E p).open_target
  g := localForm g p
  smooth := localForm_smooth g p
  symmetric _ _ _ _ := g.symm _ _ _
  positive _ hy _ hv := g.pos _ _
    ((inverseTangentEquiv (chartAt E p) (chart_mem_maximalAtlas p) hy).map_ne_zero_iff.mpr hv)

end ANNS.NormalGeometry
