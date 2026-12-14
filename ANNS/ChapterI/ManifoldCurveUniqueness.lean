module

public import ANNS.ChapterI.ManifoldLocalFlows
public import Mathlib.Topology.Connected.Clopen

/-! # Uniqueness on connected time domains, for ANNS I.8.2 -/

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
    (hv : ContMDiff 𝓘(ℝ,E) (𝓘(ℝ,E).prod 𝓘(ℝ,E)) ∞
      (fun x ↦ (⟨x,v x⟩ : TangentBundle 𝓘(ℝ,E) M)))

include hv

theorem integral_eqOn {S : Set ℝ} (hS : IsOpen S) (hc : IsPreconnected S)
    {γ η : ℝ → M} (hγ : IsMIntegralCurveOn γ v S) (hη : IsMIntegralCurveOn η v S)
    {t : ℝ} (ht : t ∈ S) (he : γ t=η t) : EqOn γ η S := by
  let : PreconnectedSpace S := isPreconnected_iff_preconnectedSpace.mp hc
  have hγc : Continuous (fun t : S ↦ γ t) :=
    continuousOn_iff_continuous_domRestrict.mp hγ.continuousOn
  have hηc : Continuous (fun t : S ↦ η t) :=
    continuousOn_iff_continuous_domRestrict.mp hη.continuousOn
  have hop : IsOpen {t : S | γ t=η t} := by
    apply isOpen_iff_mem_nhds.mpr
    intro u hu
    have hlocal := isMIntegralCurveAt_eventuallyEq_of_contMDiffAt_boundaryless
      (hv.of_le (by simp)).contMDiffAt
      (hγ.isMIntegralCurveAt (hS.mem_nhds u.2))
      (hη.isMIntegralCurveAt (hS.mem_nhds u.2)) hu
    exact (continuous_subtypeVal.tendsto u).eventually hlocal
  have hu : {t : S | γ t=η t}=univ :=
    IsClopen.eq_univ ⟨isClosed_eq hγc hηc,hop⟩ ⟨⟨t,ht⟩,he⟩
  intro u huS
  have : (⟨u,huS⟩ : S) ∈ {t : S | γ t=η t} := by rw [hu]; trivial
  exact this

theorem Data.agree (d e : Data v) {x : M} (hxd : x ∈ d.domain) (hxe : x ∈ e.domain)
    {t : ℝ} (htd : t ∈ Ioo (-d.radius) d.radius) (hte : t ∈ Ioo (-e.radius) e.radius) :
    d.flow t x=e.flow t x := by
  let S := Ioo (-d.radius) d.radius ∩ Ioo (-e.radius) e.radius
  have h0 : (0 : ℝ) ∈ S := ⟨⟨neg_neg_of_pos d.radius_pos,d.radius_pos⟩,
    ⟨neg_neg_of_pos e.radius_pos,e.radius_pos⟩⟩
  exact integral_eqOn hv (isOpen_Ioo.inter isOpen_Ioo)
    (((convex_Ioo _ _).inter (convex_Ioo _ _)).isPreconnected)
    ((d.integral x hxd).mono inter_subset_left)
    ((e.integral x hxe).mono inter_subset_right) h0
    ((d.initial x hxd).trans (e.initial x hxe).symm) ⟨htd,hte⟩

end ANNS.ManifoldLocalFlows
