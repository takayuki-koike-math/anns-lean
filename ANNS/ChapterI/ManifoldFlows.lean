module

public import ANNS.ChapterI.ManifoldFlowGluing
public import Mathlib.Topology.Compactness.Compact
public import Mathlib.Topology.Order.IntermediateValue

/-! # ANNS Proposition I.8.2: smooth local flows on manifolds -/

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

structure IsFlow (v : (x : M) → TangentSpace 𝓘(ℝ,E) x)
    (U : Set (ℝ × M)) (φ : ℝ × M → M) : Prop where
  open_domain : IsOpen U
  zero_mem : ∀ x,(0,x) ∈ U
  connected_times : ∀ x,IsConnected {t | (t,x) ∈ U}
  initial : ∀ x,φ (0,x)=x
  smooth : ContMDiffOn (𝓘(ℝ,ℝ).prod 𝓘(ℝ,E)) 𝓘(ℝ,E) ∞ φ U
  integral : ∀ x,IsMIntegralCurveOn (fun t ↦ φ (t,x)) v {t | (t,x) ∈ U}
  add : ∀ s t x,(t,x) ∈ U → (s+t,x) ∈ U → (s,φ (t,x)) ∈ U →
    φ (s,φ (t,x))=φ (s+t,x)

theorem gluedFlow_add
    (hv : ContMDiff 𝓘(ℝ,E) (𝓘(ℝ,E).prod 𝓘(ℝ,E)) ∞
      (fun x ↦ (⟨x,v x⟩ : TangentBundle 𝓘(ℝ,E) M)))
    (d : M → Data v) (hcover : ∀ p,p ∈ (d p).domain) (s t : ℝ) (x : M)
    (ht : (t,x) ∈ gluedDomain d) (hst : (s+t,x) ∈ gluedDomain d)
    (hs : (s,gluedFlow d (t,x)) ∈ gluedDomain d) :
    gluedFlow d (s,gluedFlow d (t,x))=gluedFlow d (s+t,x) := by
  let y := gluedFlow d (t,x)
  let S := {u | (u,y) ∈ gluedDomain d} ∩ {u | (u+t,x) ∈ gluedDomain d}
  have ho : IsOpen S := (gluedDomain_times_open d y).inter
    ((gluedDomain_times_open d x).preimage (continuous_id.add_const t))
  have hc : OrdConnected S := by
    constructor
    intro a ha b hb u hu
    exact ⟨(gluedDomain_times_ordConnected d y).out ha.1 hb.1 hu,
      (gluedDomain_times_ordConnected d x).out ha.2 hb.2
        ⟨by linarith [hu.1],by linarith [hu.2]⟩⟩
  have h0 : (0 : ℝ) ∈ S := ⟨(gluedFlow_initial hv d hcover y).1,by simpa using ht⟩
  have he := integral_eqOn hv ho hc.isPreconnected
    ((gluedFlow_integral hv d y).mono inter_subset_left)
    (((gluedFlow_integral hv d x).comp_add t).mono inter_subset_right) h0
    (by simpa using (gluedFlow_initial hv d hcover y).2)
  exact he ⟨hs,hst⟩

theorem glued_isFlow
    (hv : ContMDiff 𝓘(ℝ,E) (𝓘(ℝ,E).prod 𝓘(ℝ,E)) ∞
      (fun x ↦ (⟨x,v x⟩ : TangentBundle 𝓘(ℝ,E) M)))
    (d : M → Data v) (hcover : ∀ p,p ∈ (d p).domain) :
    IsFlow v (gluedDomain d) (gluedFlow d) where
  open_domain := gluedDomain_open d
  zero_mem x := (gluedFlow_initial hv d hcover x).1
  connected_times x := ⟨⟨0,(gluedFlow_initial hv d hcover x).1⟩,
    (gluedDomain_times_ordConnected d x).isPreconnected⟩
  initial x := (gluedFlow_initial hv d hcover x).2
  smooth := gluedFlow_smooth hv d
  integral := gluedFlow_integral hv d
  add := gluedFlow_add hv d hcover

omit [T2Space M] in
/-- A compact base has a common positive time width in any open neighborhood of the zero slice. -/
theorem uniform_time [CompactSpace M] {U : Set (ℝ × M)} (hU : IsOpen U)
    (h0 : ∀ x,(0,x) ∈ U) : ∃ ε > 0,Ioo (-ε) ε ×ˢ (univ : Set M) ⊆ U := by
  obtain ⟨a,b,ha,_,h0a,hMb,hab⟩ := generalized_tube_lemma
    (isCompact_singleton (x := (0 : ℝ))) (isCompact_univ (X := M)) hU
    (show ({0} : Set ℝ) ×ˢ (univ : Set M) ⊆ U from by
      rintro ⟨t,x⟩ ⟨ht,_⟩
      have ht0 : t=0 := mem_singleton_iff.mp ht
      rw [ht0]
      exact h0 x)
  obtain ⟨ε,hε,hball⟩ := Metric.mem_nhds_iff.mp (ha.mem_nhds (h0a (mem_singleton 0)))
  refine ⟨ε,hε,fun z hz ↦ hab ⟨hball ?_,hMb (mem_univ _)⟩⟩
  simpa only [Real.ball_eq_Ioo,zero_sub,zero_add] using hz.1

omit [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M] in
theorem IsFlow.restrict_time {U : Set (ℝ × M)} {φ : ℝ × M → M} (h : IsFlow v U φ)
    {ε : ℝ} (hε : 0 < ε) (hsub : Ioo (-ε) ε ×ˢ (univ : Set M) ⊆ U) :
    IsFlow v (Ioo (-ε) ε ×ˢ (univ : Set M)) φ where
  open_domain := isOpen_Ioo.prod isOpen_univ
  zero_mem x := ⟨⟨neg_neg_of_pos hε,hε⟩,mem_univ x⟩
  connected_times x := by
    have hset : {t | (t,x) ∈ Ioo (-ε) ε ×ˢ (univ : Set M)} = Ioo (-ε) ε := by
      ext t
      simp only [mem_ofPred_eq,mem_prod,mem_univ,and_true]
    rw [hset]
    exact ⟨⟨0,neg_neg_of_pos hε,hε⟩,isPreconnected_Ioo⟩
  initial := h.initial
  smooth := h.smooth.mono hsub
  integral x := (h.integral x).mono (fun _ ht ↦ hsub ht)
  add s t x ht hst hs := h.add s t x (hsub ht) (hsub hst) (hsub hs)

end ANNS.ManifoldLocalFlows

namespace ANNS.ChapterI

open ANNS.ManifoldLocalFlows

/-- ANNS I.8.2, including smooth dependence, the local group law, and connected time domains. -/
theorem proposition_8_2 {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M]
    [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M]
    (v : (x : M) → TangentSpace 𝓘(ℝ,E) x)
    (hv : ContMDiff 𝓘(ℝ,E) (𝓘(ℝ,E).prod 𝓘(ℝ,E)) ∞
      (fun x ↦ (⟨x,v x⟩ : TangentBundle 𝓘(ℝ,E) M))) :
    ∃ U φ,IsFlow v U φ := by
  choose d hd using exists_data v hv
  exact ⟨gluedDomain d,gluedFlow d,glued_isFlow hv d hd⟩

/-- The compact-manifold conclusion of ANNS I.8.2. -/
theorem proposition_8_2_compact {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M]
    [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M] [CompactSpace M]
    (v : (x : M) → TangentSpace 𝓘(ℝ,E) x)
    (hv : ContMDiff 𝓘(ℝ,E) (𝓘(ℝ,E).prod 𝓘(ℝ,E)) ∞
      (fun x ↦ (⟨x,v x⟩ : TangentBundle 𝓘(ℝ,E) M))) :
    ∃ ε > 0,∃ φ,IsFlow v (Ioo (-ε) ε ×ˢ (univ : Set M)) φ := by
  obtain ⟨U,φ,hφ⟩ := proposition_8_2 v hv
  obtain ⟨ε,hε,hsub⟩ := uniform_time hφ.open_domain hφ.zero_mem
  exact ⟨ε,hε,φ,hφ.restrict_time hε hsub⟩

end ANNS.ChapterI
