module

public import ANNS.ChapterIII.CurveTwistMetric

/-! # ANNS v1.2, III.2.177. Curvature after taking the root on the original bundle

Both metric transfer and extraction of the root can be read in the same
holomorphic coordinates. This gives the equality of curvature matrices
with the constant 1/r, independently of the positivity assertion.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 6800
set_option maxHeartbeats 2350000
set_option synthInstance.maxHeartbeats 310000

open CategoryTheory TopologicalSpace Opposite Set Filter
open scoped Topology Classical
namespace ANNS.ChapterIII.ComplexGeometry.CurveIntegration

open HolBundle HolBundle.Presentation HolBundle.Presentation.Hodge
open KodairaEmbedding KodairaEmbedding.MetricTransfer Atlas
open Plurisubharmonic Plurisubharmonic.Strict
open scoped ContDiff ComplexOrder

variable {X : Type} [TopologicalSpace X] {A : Atlas X}

open Plurisubharmonic.PotentialCurrent

variable {n r : ℕ} (b : A.Pure n)

theorem transported_curvature {P L : HolBundle.Object A 1}
    (u : P.data.Iso L.data) (h : P.data.Metric) (x : X) :
    centralCurvature (transportedMetric u h) b x = centralCurvature h b x := by
  obtain ⟨i,hi⟩ := P.data.cover x
  let d := P.data.display ⟨n,b.coord x⟩ (b.admitted x) (P.data.localFrame i)
  have hd : x ∈ d.base := ⟨b.mem x,hi⟩
  have e : ((transportedMetric u h).weight (send u d) ∘ (b.coord x).symm) =ᶠ[𝓝 (b.coord x x)]
      (h.weight d ∘ (b.coord x).symm) := by
    filter_upwards [d.domain.isOpen.eventually_mem (d.to_domain hd)] with y hy
    exact transported_weight u h d (d.from_domain hy)
  refine (central_in L (transportedMetric u h) b (send u d).frame (d.valid hd)).trans ?_
  exact (same_hessian e).trans (central_in P h b (P.data.localFrame i) hi).symm

variable [T2Space X] [ParacompactSpace X]

theorem curvature_root (L : HolBundle.Object A 1) (h : L.data.Metric)
    (k : (Line.power L r).data.Metric) (hr : 0 < r) (x : X) :
    centralCurvature (rootMetric L h k) b x = (r : ℝ)⁻¹ • centralCurvature k b x := by
  obtain ⟨i,hi⟩ := L.data.cover x
  let d := L.data.display ⟨n,b.coord x⟩ (b.admitted x) (L.data.localFrame i)
  have hd : x ∈ d.base := ⟨b.mem x,hi⟩
  obtain ⟨a,ha,he⟩ := root_weight L h k hr d hd
  let p := (Line.power L r).data.display ⟨n,b.coord x⟩ (b.admitted x) a.frame
  have hp : x ∈ p.base := ⟨b.mem x,a.valid ha⟩
  have hs : ContDiffAt ℝ 2 (k.weight p ∘ (b.coord x).symm) (b.coord x x) :=
    ((k.smooth_weight p).contDiffAt (p.domain.isOpen.mem_nhds (p.to_domain hp))).of_le (by simp)
  have eq : ((rootMetric L h k).weight d ∘ (b.coord x).symm) =ᶠ[𝓝 (b.coord x x)]
      (r : ℝ)⁻¹ • (k.weight p ∘ (b.coord x).symm) := by
    filter_upwards [((b.coord x).tendsto_symm (b.mem x)).eventually he] with y hy
    exact hy
  rw [central_in L _ b (L.data.localFrame i) hi,
    central_in (Line.power L r) k b a.frame (a.valid ha)]
  exact (same_hessian eq).trans (matrix_smul hs _)

theorem twist_curvature (M Q : HolBundle.Object A 1) (g : M.data.Metric)
    (v : Q.data.IsUnitaryFlat) (d : ℕ) (x : X) :
    centralCurvature (twistMetric M Q g v d) b x = d • centralCurvature g b x := by
  rw [twistMetric,productMetric_curvature,central_zero Q b v,power_curvature,add_zero]

end ANNS.ChapterIII.ComplexGeometry.CurveIntegration
