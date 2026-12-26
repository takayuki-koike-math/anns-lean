module

public import ANNSUedaBridge.Koike410PBidisc

/-! # ANNS V.4.10. Comparison of scalar holomorphy on the two surface models -/

@[expose] public section
open Set Filter Function
open scoped Topology ContDiff Classical ComplexConjugate
open ANNS.ChapterIII ANNS.ChapterIII.ComplexTangent
open TopologicalSpace ANNS.ChapterIII.ComplexGeometry
open ANNS.ChapterIII.ComplexGeometry.Atlas ANNS.ChapterIII.FlatPrimitive
open scoped Manifold
namespace ANNS.ChapterV.Affine
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 220000
set_option maxRecDepth 5900
set_option Elab.async false
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {A : Atlas X} {B : Atlas Y} {J : Type} {n : ℕ}
    {L : HolBundle.Object A 1} {D : Presentation B J L}
    {x : X} {y : Y} {i j : J}

open LinearPart Plurisubharmonic AnalyticGeometry
namespace Projective

namespace PlaneModel

local notation "I₂" => 𝓘(ℂ,ℂ × ℂ)
variable (c : Covered A) {e : OpenPartialHomeomorph X (ℂ × ℂ)}

theorem forward_map (a : Admitted A e) :
    letI := charts c
    ContMDiffOn I₂ I₂ ∞ e e.source := by
  let := charts c
  let := manifold c
  exact contMDiffOn_of_mem_maximalAtlas (IsManifold.subset_maximalAtlas
    (show e ∈ _root_.atlas (ℂ × ℂ) X from a))

theorem backward_map (a : Admitted A e) :
    letI := charts c
    ContMDiffOn I₂ I₂ ∞ e.symm e.target := by
  let := charts c
  let := manifold c
  exact contMDiffOn_symm_of_mem_maximalAtlas (IsManifold.subset_maximalAtlas
    (show e ∈ _root_.atlas (ℂ × ℂ) X from a))

theorem of_smooth {p : ℂ × ℂ} {f : ℂ × ℂ → ℂ} (h : ContDiffAt ℂ ∞ f p) :
    AnalyticAt ℂ f p := by
  have u : ContDiffAt ℂ 1 f p := h.of_le (by simp)
  obtain ⟨V,hv,ho,hp⟩ := mem_nhds_iff.mp (u.eventually (by simp))
  exact Oka.Cauchy.analyticOnNhd_of_differentiableOn ho
    (fun _ hx => ((show ContDiffAt ℂ 1 f _ from hv hx).differentiableAt one_ne_zero).differentiableWithinAt)
    p hp

theorem scalar {f : X → ℂ} :
    letI := charts c
    A.Good f x ↔ ContMDiffAt I₂ 𝓘(ℂ) ∞ f x := by
  let := charts c
  obtain ⟨e,a,h⟩ := c x
  have k := e.map_source h
  have u := (forward_map c a).contMDiffAt (e.open_source.mem_nhds h)
  have v := (backward_map c a).contMDiffAt (e.open_target.mem_nhds k)
  constructor
  · intro hf
    have g : A.Good f (e.symm (e x)) := by rwa [e.left_inv h]
    have b := analytic (g.comp (a.backward _ k))
    apply ((b.contDiffAt (n := ∞)).contMDiffAt.comp x u).congr_of_eventuallyEq
    exact (e.eventually_left_inverse h).mono fun _ eq => congrArg f eq.symm
  intro hf
  have g : ContMDiffAt I₂ 𝓘(ℂ) ∞ f (e.symm (e x)) := by rwa [e.left_inv h]
  have b := good (of_smooth (g.comp _ v).contDiffAt)
  apply (b.comp (a.forward _ h)).congr
  exact (e.eventually_left_inverse h).mono fun _ eq => congrArg f eq

end PlaneModel

end Projective

end
end ANNS.ChapterV.Affine
