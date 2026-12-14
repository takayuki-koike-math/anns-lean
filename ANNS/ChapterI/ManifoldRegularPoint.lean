module

public import ANNS.ChapterI.SubmersionCoordinates
public import ANNS.ChapterI.RegularFiber
public import Mathlib.Geometry.Manifold.ContMDiff.Atlas
public import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace

/-! # Transporting regular-point normal forms to manifolds, ANNS I.8.1(i) -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set Function
open scoped Manifold ContDiff

namespace ANNS.ManifoldRegularPoint

variable {E F M N : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]
    [TopologicalSpace M] [ChartedSpace E M]
    [TopologicalSpace N] [ChartedSpace F N]

def expression (f : M → N) (p : M) : E → F :=
  chartAt F (f p) ∘ f ∘ (chartAt E p).symm

def domain (f : M → N) (p : M) : Set E :=
  (chartAt E p).target ∩ (chartAt E p).symm ⁻¹' f ⁻¹' (chartAt F (f p)).source

theorem domain_open {f : M → N} (hf : Continuous f) (p : M) :
    IsOpen (domain (E := E) (F := F) f p) :=
  (chartAt E p).isOpen_inter_preimage_symm ((chartAt F (f p)).open_source.preimage hf)

theorem base_mem_domain (f : M → N) (p : M) :
    chartAt E p p ∈ domain (E := E) (F := F) f p := by
  refine ⟨(chartAt E p).map_source (mem_chart_source E p),?_⟩
  change f ((chartAt E p).symm (chartAt E p p)) ∈ (chartAt F (f p)).source
  rw [(chartAt E p).left_inv (mem_chart_source E p)]
  exact mem_chart_source F (f p)

theorem expression_base (f : M → N) (p : M) :
    expression (E := E) (F := F) f p (chartAt E p p) = chartAt F (f p) (f p) := by
  unfold expression
  simp only [comp_apply,(chartAt E p).left_inv (mem_chart_source E p)]

variable [NormedSpace ℝ E] [CompleteSpace E] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    [IsManifold 𝓘(ℝ,E) ∞ M] [IsManifold 𝓘(ℝ,F) ∞ N]

omit [CompleteSpace E] [FiniteDimensional ℝ F] in
theorem expression_smooth {f : M → N} (hf : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,F) ∞ f) (p : M) :
    ContDiffOn ℝ ∞ (expression (E := E) (F := F) f p) (domain (E := E) (F := F) f p) := by
  simpa only [expression,domain,mfld_simps] using (contMDiff_iff.mp hf).2 p (f p)

omit [CompleteSpace E] [FiniteDimensional ℝ F]
    [IsManifold 𝓘(ℝ, E) ∞ M] [IsManifold 𝓘(ℝ, F) ∞ N] in
theorem expression_derivative_surjective {f : M → N}
    (hf : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,F) ∞ f) (p : M)
    (hreg : Surjective (mfderiv 𝓘(ℝ,E) 𝓘(ℝ,F) f p)) :
    Surjective (fderiv ℝ (expression (E := E) (F := F) f p) (chartAt E p p)) := by
  have hd := (hf.mdifferentiable (by simp) p).mfderiv
  rw [hd] at hreg
  intro w
  obtain ⟨v,hv⟩ := hreg ((tangentSpaceCastModel 𝓘(ℝ,F) (f p)).symm w)
  refine ⟨tangentSpaceCastModel 𝓘(ℝ,E) p v,?_⟩
  have h := congrArg (tangentSpaceCastModel 𝓘(ℝ,F) (f p)) hv
  simpa only [ContinuousLinearMap.comp_apply,ContinuousLinearEquiv.coe_coe,
    ContinuousLinearEquiv.apply_symm_apply,expression,writtenInExtChartAt,mfld_simps,
    fderivWithin_univ] using h

/-- The normal form at an actual regular point of a smooth map of boundaryless manifolds. -/
theorem exists_normal_coordinates {f : M → N}
    (hf : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,F) ∞ f) (p : M)
    (hreg : Surjective (mfderiv 𝓘(ℝ,E) 𝓘(ℝ,F) f p)) :
    let K := (fderiv ℝ (expression (E := E) (F := F) f p) (chartAt E p p)).ker
    ∃ A : OpenPartialHomeomorph M (F × K),p ∈ A.source ∧ A p=0 ∧
      MapsTo f A.source (chartAt F (f p)).source ∧
      ContMDiffOn 𝓘(ℝ,E) 𝓘(ℝ,F × K) ∞ A A.source ∧
      ContMDiffOn 𝓘(ℝ,F × K) 𝓘(ℝ,E) ∞ A.symm A.target ∧
      ∀ x ∈ A.source,(A x).1 = chartAt F (f p) (f x)-chartAt F (f p) (f p) := by
  dsimp only
  obtain ⟨H,hpH,hHU,hH0,hHfst,hHc,hHi⟩ := ANNS.SubmersionCoordinates.exists_normalForm
    (domain_open (E := E) (F := F) hf.continuous p) (expression_smooth hf p)
    (base_mem_domain (E := E) (F := F) f p) (expression_derivative_surjective hf p hreg)
  let C := chartAt E p
  let A := C.trans H
  have hmap : MapsTo f A.source (chartAt F (f p)).source := by
    intro x hx
    have hm := (hHU hx.2).2
    change f (C.symm (C x)) ∈ (chartAt F (f p)).source at hm
    rwa [C.left_inv hx.1] at hm
  refine ⟨A,⟨mem_chart_source E p,hpH⟩,hH0,hmap,?_,?_,?_⟩
  · exact hHc.contMDiffOn.comp (contMDiffOn_chart.mono (fun _ hx ↦ hx.1)) (fun _ hx ↦ hx.2)
  · exact contMDiffOn_chart_symm.comp (hHi.contMDiffOn.mono (fun _ hy ↦ hy.1))
      (fun _ hy ↦ hy.2)
  · intro x hx
    change (H (C x)).1 = _
    rw [hHfst,expression_base]
    change chartAt F (f p) (f (C.symm (C x))) - _ = _
    rw [C.left_inv hx.1]

/-- The actual fiber has the open-kernel slice coordinates of the Appendix proof.
The parameterization and the ambient coordinate projection are smooth. -/
theorem exists_fiber_coordinates {f : M → N}
    (hf : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,F) ∞ f) (p : M)
    (hreg : Surjective (mfderiv 𝓘(ℝ,E) 𝓘(ℝ,F) f p)) :
    let K := (fderiv ℝ (expression (E := E) (F := F) f p) (chartAt E p p)).ker
    ∃ A : OpenPartialHomeomorph M (F × K),p ∈ A.source ∧ A p=0 ∧
      (∀ x ∈ A.source,f x=f p ↔ (A x).1=0) ∧
      Nonempty ({x : M // x ∈ A.source ∧ f x=f p} ≃ₜ ANNS.RegularFiber.slice A) ∧
      IsOpen (ANNS.RegularFiber.slice A) ∧
      ContMDiffOn 𝓘(ℝ,K) 𝓘(ℝ,E) ∞ (fun z : K ↦ A.symm (0,z))
        (ANNS.RegularFiber.slice A) ∧
      ContMDiffOn 𝓘(ℝ,E) 𝓘(ℝ,K) ∞ (fun x ↦ (A x).2) A.source := by
  dsimp only
  obtain ⟨A,hp,h0,hm,hc,hi,he⟩ := exists_normal_coordinates hf p hreg
  have hlevel (x : M) (hx : x ∈ A.source) : f x=f p ↔ (A x).1=0 := by
    rw [he x hx,sub_eq_zero]
    exact ⟨congrArg (chartAt F (f p)),
      (chartAt F (f p)).injOn (hm hx) (mem_chart_source F (f p))⟩
  refine ⟨A,hp,h0,hlevel,⟨ANNS.RegularFiber.fiberHomeomorph f (f p) A hlevel⟩,
    ANNS.RegularFiber.isOpen_slice A,?_,?_⟩
  · exact hi.comp (contDiff_const.prodMk contDiff_id).contMDiff.contMDiffOn
      (fun _ hz ↦ hz)
  · exact contDiff_snd.contMDiff.comp_contMDiffOn hc

/-- The fiber is closed in the ambient manifold, as required for proper embedding. -/
theorem isClosed_fiber [T1Space N] {f : M → N} (hf : Continuous f) (q : N) :
    IsClosed {x : M | f x=q} := isClosed_singleton.preimage hf

end ANNS.ManifoldRegularPoint
