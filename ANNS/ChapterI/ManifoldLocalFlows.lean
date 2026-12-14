module

public import ANNS.ChapterI.ManifoldFlowCharts

/-! # Local smooth manifold flows on product neighborhoods, ANNS I.8.2 -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set Function
open scoped Manifold ContDiff

namespace ANNS.ManifoldLocalFlows

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]

structure Data (v : (x : M) → TangentSpace 𝓘(ℝ,E) x) where
  radius : ℝ
  radius_pos : 0 < radius
  domain : Set M
  open_domain : IsOpen domain
  flow : ℝ → M → M
  initial : ∀ x ∈ domain,flow 0 x=x
  integral : ∀ x ∈ domain,IsMIntegralCurveOn (fun t ↦ flow t x) v (Ioo (-radius) radius)
  smooth : ContMDiffOn (𝓘(ℝ,ℝ).prod 𝓘(ℝ,E)) 𝓘(ℝ,E) ∞ (uncurry flow)
    (Ioo (-radius) radius ×ˢ domain)

theorem exists_data [FiniteDimensional ℝ E]
    (v : (x : M) → TangentSpace 𝓘(ℝ,E) x)
    (hv : ContMDiff 𝓘(ℝ,E) (𝓘(ℝ,E).prod 𝓘(ℝ,E)) ∞
      (fun x ↦ (⟨x,v x⟩ : TangentBundle 𝓘(ℝ,E) M))) (p : M) :
    ∃ d : Data v,p ∈ d.domain := by
  have : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  let C := chartAt E p
  obtain ⟨ε,V,φ,hp,hφ,hsm,_,_⟩ := ANNS.ChapterI.corollary_4_19 C.open_target
    (ANNS.ManifoldFlowCharts.coordinateField_smooth v p hv) (C.map_source (mem_chart_source E p))
  let W := C.source ∩ C ⁻¹' V
  let ψ := fun t x ↦ C.symm (φ t (C x))
  have hW : IsOpen W := C.isOpen_inter_preimage hφ.open_domain
  have hψ : ContMDiffOn (𝓘(ℝ,ℝ).prod 𝓘(ℝ,E)) 𝓘(ℝ,E) ∞ (uncurry ψ)
      (Ioo (-ε) ε ×ˢ W) := by
    have hchart : ContMDiffOn (𝓘(ℝ,ℝ).prod 𝓘(ℝ,E)) 𝓘(ℝ,ℝ × E) ∞
        (fun z : ℝ × M ↦ (z.1,C z.2)) (Ioo (-ε) ε ×ˢ W) :=
      (contMDiffOn_prod_module_iff _).mpr ⟨contMDiffOn_fst,
        contMDiffOn_chart.comp contMDiffOn_snd (fun _ hz ↦ hz.2.1)⟩
    have hcomp := hsm.contMDiffOn.comp hchart (fun _ hz ↦ ⟨hz.1,hz.2.2⟩)
    exact contMDiffOn_chart_symm.comp hcomp (fun z hz ↦ hφ.mapsTo z.1 hz.1 (C z.2) hz.2.2)
  refine ⟨{
    radius := ε
    radius_pos := hφ.time_pos
    domain := W
    open_domain := hW
    flow := ψ
    initial := ?_
    integral := ?_
    smooth := hψ },⟨mem_chart_source E p,hp⟩⟩
  · intro x hx
    dsimp [ψ]
    rw [hφ.initial (C x) hx.2,C.left_inv hx.1]
  · intro x hx
    exact ANNS.ManifoldFlowCharts.integralCurve_of_coordinate v p
      (fun t ht ↦ hφ.mapsTo t ht (C x) hx.2) (fun t ht ↦ hφ.hasDeriv (C x) hx.2 t ht)

end ANNS.ManifoldLocalFlows
