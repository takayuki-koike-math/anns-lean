module

public import ANNS.ChapterI.ManifoldCurveUniqueness

/-! # Gluing the local manifold flows in ANNS I.8.2 -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set Function Filter
open scoped Manifold ContDiff Topology

namespace ANNS.ManifoldLocalFlows

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M]
    {v : (x : M) → TangentSpace 𝓘(ℝ,E) x}

def gluedDomain (d : M → Data v) : Set (ℝ × M) :=
  ⋃ p,Ioo (-(d p).radius) (d p).radius ×ˢ (d p).domain

omit [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M] in
theorem gluedDomain_open (d : M → Data v) : IsOpen (gluedDomain d) :=
  isOpen_iUnion (fun p ↦ isOpen_Ioo.prod (d p).open_domain)

def gluedFlow (d : M → Data v) (z : ℝ × M) : M := by
  classical
  exact if h : z ∈ gluedDomain d then
    (d (Classical.choose (mem_iUnion.mp h))).flow z.1 z.2 else z.2

variable (hv : ContMDiff 𝓘(ℝ,E) (𝓘(ℝ,E).prod 𝓘(ℝ,E)) ∞
      (fun x ↦ (⟨x,v x⟩ : TangentBundle 𝓘(ℝ,E) M)))

include hv

theorem gluedFlow_eq (d : M → Data v) (p : M) {z : ℝ × M}
    (hz : z ∈ Ioo (-(d p).radius) (d p).radius ×ˢ (d p).domain) :
    gluedFlow d z=(d p).flow z.1 z.2 := by
  have hU : z ∈ gluedDomain d := mem_iUnion.mpr ⟨p,hz⟩
  simp only [gluedFlow,dite_eq_left hU]
  have hchosen := Classical.choose_spec (mem_iUnion.mp hU)
  exact Data.agree hv _ _ hchosen.2 hz.2 hchosen.1 hz.1

theorem gluedFlow_smooth (d : M → Data v) :
    ContMDiffOn (𝓘(ℝ,ℝ).prod 𝓘(ℝ,E)) 𝓘(ℝ,E) ∞ (gluedFlow d) (gluedDomain d) := by
  intro z hz
  obtain ⟨p,hp⟩ := mem_iUnion.mp hz
  have hloc : ContMDiffOn (𝓘(ℝ,ℝ).prod 𝓘(ℝ,E)) 𝓘(ℝ,E) ∞ (gluedFlow d)
      (Ioo (-(d p).radius) (d p).radius ×ˢ (d p).domain) :=
    (d p).smooth.congr (fun y hy ↦ gluedFlow_eq hv d p hy)
  exact (hloc.contMDiffAt ((isOpen_Ioo.prod (d p).open_domain).mem_nhds hp)).contMDiffWithinAt

theorem gluedFlow_integral (d : M → Data v) (x : M) :
    IsMIntegralCurveOn (fun t ↦ gluedFlow d (t,x)) v {t | (t,x) ∈ gluedDomain d} := by
  intro t ht
  obtain ⟨p,hp⟩ := mem_iUnion.mp ht
  have he : (fun t ↦ gluedFlow d (t,x)) =ᶠ[𝓝 t] (fun t ↦ (d p).flow t x) := by
    filter_upwards [Ioo_mem_nhds hp.1.1 hp.1.2] with u hu
    exact gluedFlow_eq hv d p ⟨hu,hp.2⟩
  have hd := ((d p).integral x hp.2).isMIntegralCurveAt
    (Ioo_mem_nhds hp.1.1 hp.1.2) |>.hasMFDerivAt
  have hval := he.self_of_nhds
  apply HasMFDerivAt.hasMFDerivWithinAt
  rw [hval]
  exact hd.congr_of_eventuallyEq he

omit hv [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M] in
theorem gluedDomain_times_open (d : M → Data v) (x : M) :
    IsOpen {t | (t,x) ∈ gluedDomain d} :=
  (gluedDomain_open d).preimage (continuous_id.prodMk continuous_const)

omit hv [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M] in
theorem gluedDomain_times_ordConnected (d : M → Data v) (x : M) :
    OrdConnected {t | (t,x) ∈ gluedDomain d} := by
  constructor
  intro a ha b hb u hu
  obtain ⟨p,hp⟩ := mem_iUnion.mp ha
  obtain ⟨q,hq⟩ := mem_iUnion.mp hb
  apply mem_iUnion.mpr
  by_cases h : (d p).radius ≤ (d q).radius
  · exact ⟨q,⟨⟨by linarith [hp.1.1,hu.1],by linarith [hq.1.2,hu.2]⟩,hq.2⟩⟩
  · exact ⟨p,⟨⟨by linarith [hp.1.1,hu.1],by linarith [hq.1.2,hu.2]⟩,hp.2⟩⟩

theorem gluedFlow_initial (d : M → Data v) (hcover : ∀ p,p ∈ (d p).domain) (x : M) :
    (0,x) ∈ gluedDomain d ∧ gluedFlow d (0,x)=x := by
  have hm : (0,x) ∈ Ioo (-(d x).radius) (d x).radius ×ˢ (d x).domain :=
    ⟨⟨neg_neg_of_pos (d x).radius_pos,(d x).radius_pos⟩,hcover x⟩
  exact ⟨mem_iUnion.mpr ⟨x,hm⟩,(gluedFlow_eq hv d x hm).trans ((d x).initial x (hcover x))⟩

end ANNS.ManifoldLocalFlows
