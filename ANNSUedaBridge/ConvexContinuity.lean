module

public import ANNSUedaBridge.ConvexDiscs

/-! # ANNS V.3.6. The continuity principle transported to the surface. -/

@[expose] public section
open Set Filter Function
open scoped Topology Manifold ContDiff Classical
namespace ANNS.ChapterV.Pseudoconvexity
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1750000
set_option synthInstance.maxHeartbeats 220000
set_option maxRecDepth 4200


open TopologicalSpace Metric
open ANNS.ChapterIII ANNS.ChapterIII.ComplexTangent
open Cartan Cartan.Boundary
variable {X E : Type} [TopologicalSpace X]
  [NormedAddCommGroup E] [NormedSpace ℂ E] [ChartedSpace E X]
  {Z U W : Set X} {x : X} {n : ℕ} {z : ℂ} {r : ℝ}
local notation "Iₑ" => 𝓘(ℂ,E)


theorem Discs.center {G : ℂ × ℝ → H n} {V : Opens (H n)}
    (h : Discs (H n) (V : Set (H n)) G z) (hv : DomainConvex V) :
    G (z,0) ∈ V := by
  obtain ⟨Y,hy,T,ht,he⟩ := mem_nhds_prod_iff.mp h
  obtain ⟨r,hr,hs⟩ := Metric.nhds_basis_closedBall.mem_iff.mp hy
  obtain ⟨δ,hδ,hu⟩ := Metric.nhds_basis_closedBall.mem_iff.mp ht
  have hi (s : ℝ) (hc : s ∈ Icc 0 δ) : s ∈ T :=
    hu (by simpa [mem_closedBall,Real.norm_eq_abs,abs_of_nonneg hc.1] using hc.2)
  let B := sphere z r ×ˢ Icc (0:ℝ) δ
  have hb : B ⊆ Y ×ˢ T :=
    fun p hp => ⟨hs (sphere_subset_closedBall hp.1),hi p.2 hp.2⟩
  have hk : IsCompact (G '' B) := ((isCompact_sphere z r).prod isCompact_Icc).image_of_continuousOn
    (fun _ hp => (he (hb hp)).1.continuousWithinAt)
  have hj : G '' B ⊆ V := by
    rintro _ ⟨p,hp,rfl⟩
    refine (he (hb hp)).2.2 hp.2.1 ?_
    rintro rfl
    exact hr.ne (by simpa using mem_sphere.mp hp.1)
  refine continuity_principle hv (G := fun s y => G (y,s)) hr hk hj ?_ h.limit.1
  filter_upwards [Ioo_mem_nhdsGT hδ] with s hs'
  have htt : s ∈ Icc 0 δ := ⟨hs'.1.le,hs'.2.le⟩
  refine ⟨fun y hy' => ?_,fun y hy' => ?_,fun y hy' => ⟨(y,s),⟨hy',htt⟩,rfl⟩⟩
  · exact analytic (he (a := (y,s)) ⟨hs hy',hi _ htt⟩).2.1
  · exact (he (a := (y,s)) ⟨hs hy',hi _ htt⟩).2.2 hs'.1.le
      (fun e => hs'.1.ne' (congrArg Prod.snd e))

theorem Local.continuity {G : ℂ × ℝ → X} (h : Local E U) (d : Discs E U G z) :
    G (z,0) ∈ U := by
  by_contra hn
  have hf : G (z,0) ∈ frontier U := by rw [h.1.frontier_eq]; exact ⟨d.limit.2,hn⟩
  obtain ⟨n,e,V,hx,he,_,hv,hm⟩ := h.2 _ hf
  have ha : ∀ᶠ x in 𝓝 (G (z,0)), ContMDiffAt Iₑ 𝓘(ℂ,H n) ∞ e x := by
    filter_upwards [e.open_source.mem_nhds hx] with x h'
    exact he.contMDiffAt (e.open_source.mem_nhds h')
  exact hn (hm.self_of_nhds.mpr ((d.map ha hm).center hv))

end
end ANNS.ChapterV.Pseudoconvexity
