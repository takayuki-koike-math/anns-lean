module

public import ANNS.ChapterIII.UnderlyingSmooth
public import Oka.Family

/-! # ANNS III.2.2. Mathlib regularity in the atlas of a pure-dimensional complex manifold -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
namespace ANNS.ChapterIII.ComplexGeometry

open AlgebraicGeometry ANNS.ChapterII ANNS.ChapterII.Ringed ComplexTangent Filter Set
open scoped Topology Manifold ContDiff Classical

variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    {n m k : ℕ}

namespace Atlas

variable {A : Atlas X} {B : Atlas Y} {C : Atlas Z} {F : X → Y} {G : Y → Z}
    {x : X} {f g : X → ℂ}

namespace Pure

variable (h : A.Pure n) (k : B.Pure m)

theorem contMDiffAt_iff :
    letI := h.charted
    letI := k.charted
    A.RegularAt B F x ↔ ContMDiffAt 𝓘(ℂ,H n) 𝓘(ℂ,H m) ω F x := by
  let := h.charted
  let := k.charted
  rw [h.chart_iff k,_root_.contMDiffAt_iff,modelWithCornersSelf_coe,range_id,
    contDiffWithinAt_univ]
  exact and_congr_right fun _ ↦ ⟨fun t ↦ t.contDiffAt,fun t ↦ t.analyticAt⟩

theorem smooth (hf : A.Regular B F) (r : ℕ∞ω) :
    letI := h.charted
    letI := k.charted
    ContMDiff 𝓘(ℝ,H n) 𝓘(ℝ,H m) r F := by
  let := h.charted
  let := k.charted
  intro p
  obtain ⟨hc,hd⟩ := (h.chart_iff k).mp (hf p)
  exact _root_.contMDiffAt_iff.mpr ⟨hc,(hd.contDiffAt.restrict_scalars ℝ).contDiffWithinAt⟩

theorem coordinate_analytic {f : H n → H m} {D : Set (H n)} (ho : IsOpen D)
    (hf : DifferentiableOn ℂ f D) : AnalyticOnNhd ℂ f D := by
  intro p hp
  apply (analyticAt_pi_iff (f := fun i z ↦ f z i)).mpr
  intro i
  apply Oka.Cauchy.analyticOnNhd_of_differentiableOn ho _ p hp
  exact (differentiable_apply i).comp_differentiableOn hf

theorem mdifferentiable_iff :
    letI := h.charted
    letI := k.charted
    A.Regular B F ↔ MDifferentiable 𝓘(ℂ,H n) 𝓘(ℂ,H m) F := by
  let := h.charted
  let := k.charted
  let := h.complex 1
  let := k.complex 1
  refine ⟨fun ha p ↦ ((h.contMDiffAt_iff k).mp (ha p)).mdifferentiableAt (by simp),?_⟩
  intro hF p
  let e := h.coord p
  let d := k.coord (F p)
  let D := e.target ∩ e.symm ⁻¹' (F ⁻¹' d.source)
  have he : p ∈ e.source := h.mem p
  have hd : F p ∈ d.source := k.mem (F p)
  have ho : IsOpen D := e.symm.isOpen_inter_preimage (d.open_source.preimage hF.continuous)
  have hp : e p ∈ D := ⟨e.map_source he,by
    change F (e.symm (e p)) ∈ d.source
    rwa [e.left_inv he]⟩
  refine (h.chart_iff k).mpr ⟨hF.continuous.continuousAt,coordinate_analytic ho ?_ _ hp⟩
  intro z hz
  have ht := (mdifferentiableAt_iff_of_mem_source (I := 𝓘(ℂ,H n)) (I' := 𝓘(ℂ,H m))
    (f := F) (x := p) (y := F p) (x' := e.symm z) (e.map_target hz.1) hz.2).mp (hF _)
  have hr := ht.2
  rw [modelWithCornersSelf_coe,range_id,differentiableWithinAt_univ] at hr
  change DifferentiableAt ℂ (d ∘ F ∘ e.symm) (e (e.symm z)) at hr
  rw [e.right_inv hz.1] at hr
  exact hr.differentiableWithinAt

end Pure

end Atlas

end ANNS.ChapterIII.ComplexGeometry
