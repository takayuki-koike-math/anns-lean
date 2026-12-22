module

public import ANNSUeda.Boxes
public import ANNS.ChapterIII.JetTransitionData

/-! # ANNS V.4.6. Comparing the two complex surface models and their local holomorphicity. -/

@[expose] public section
open Set Filter Function
open scoped Topology Manifold ContDiff Classical
open ANNS.ChapterIV.SmoothCurve ANNS.ChapterIII ComplexGeometry ANNS.ChapterIII.ComplexTangent
namespace ANNS.ChapterV.Surface
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1900000
set_option synthInstance.maxHeartbeats 250000
set_option maxRecDepth 5700
variable {X : Type} [TopologicalSpace X] [ChartedSpace (ℂ × ℂ) X]
    [IsManifold 𝓘(ℂ,ℂ × ℂ) ∞ X] {Z : Set X}
    {x : X} {z : Z} {J : Type} {Ω : Set X}
    {A : System Z J Ω} {m : ℕ}

local notation "E" => ℂ × ℂ
local notation "I₂" => 𝓘(ℂ,ℂ × ℂ)

abbrev pair : H 2 ≃L[ℂ] E := ContinuousLinearEquiv.finTwoArrow ℂ ℂ

theorem pair_first (p : E) : pair.symm p 0 = p.1 := rfl
theorem pair_last (p : E) : pair.symm p 1 = p.2 := rfl

theorem scalar_analytic {f : E → ℂ} {p : E} (h : ContDiffAt ℂ ∞ f p) :
    AnalyticAt ℂ f p := by
  have hh : ∀ᶠ y in 𝓝 p, ContDiffAt ℂ 1 f y := (h.of_le (by simp : (1:ℕ∞ω) ≤ ∞)).eventually (by simp)
  obtain ⟨D,hD,ho,hp⟩ := mem_nhds_iff.mp hh
  exact Ueda.Analyticity.analyticOnNhd_of_differentiableOn_plane ho
    (fun x hx => ((show ContDiffAt ℂ 1 f x from hD hx).differentiableAt
      (by simp)).differentiableWithinAt) p hp

theorem pair_analytic {f : E → E} {p : E} (h : ContDiffAt ℂ ∞ f p) : AnalyticAt ℂ f p :=
  (scalar_analytic h.fst).prod (scalar_analytic h.snd)

def encode (e : OpenPartialHomeomorph X E) : Chart X :=
  ⟨2,e.trans pair.symm.toHomeomorph.toOpenPartialHomeomorph⟩

omit [ChartedSpace E X] [IsManifold I₂ ∞ X] in
theorem source (e : OpenPartialHomeomorph X E) : (encode e).e.source = e.source := by
  ext y
  change y ∈ e.source ∩ e ⁻¹' univ ↔ _
  simp

structure Bihol (e : OpenPartialHomeomorph X E) : Prop where
  fwd : ContMDiffOn I₂ I₂ ∞ e e.source
  inv : ContMDiffOn I₂ I₂ ∞ e.symm e.target

variable {e d : OpenPartialHomeomorph X E}

omit [IsManifold I₂ ∞ X] in
theorem Bihol.regular (he : Bihol e) (hd : Bihol d)
    (hx : x ∈ e.source) (hy : x ∈ d.source) :
    Chart.RegularAt (encode e) (encode d) id x := by
  have hi := he.inv.contMDiffAt (e.open_target.mem_nhds (e.map_source hx))
  have hf := hd.fwd.contMDiffAt (d.open_source.mem_nhds hy)
  have hf' : ContMDiffAt I₂ I₂ ∞ d (e.symm (e x)) := by rwa [e.left_inv hx]
  have h := pair_analytic (hf'.comp (e x) hi).contDiffAt
  have ht : AnalyticAt ℂ (d ∘ e.symm) (pair (pair.symm (e x))) := by
    rwa [pair.apply_symm_apply]
  refine ⟨continuousAt_id,?_⟩
  exact (pair.symm.analyticAt _).comp (ht.comp (pair.analyticAt _))

theorem standard (x : X) : Bihol (chartAt E x) :=
  ⟨contMDiffOn_chart,contMDiffOn_chart_symm⟩

def modelAtlas (X : Type) [TopologicalSpace X] [ChartedSpace E X] [IsManifold I₂ ∞ X] :
    Atlas X where
  chart x := encode (chartAt E x)
  mem x := by rw [source]; exact mem_chart_source _ _
  transition x y := by
    rw [source,source]
    exact fun h k => (standard x).regular (standard y) h k

end
end ANNS.ChapterV.Surface
