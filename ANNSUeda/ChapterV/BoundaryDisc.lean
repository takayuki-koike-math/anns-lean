module

public import ANNSUeda.ChapterV.IncreasingDisc

/-! # ANNS V.4.6(ii). Strict plurisubharmonicity pushes a disc inside the superlevel. -/

@[expose] public section
open Set Filter Function
open scoped Topology Manifold ContDiff
namespace ANNS.ChapterV
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 185000
set_option maxRecDepth 4096
variable {X : Type} [TopologicalSpace X] {Z : Set X}
  {u v ψ φ r s : X → ℝ} {a b c : ℝ}

open ANNS.ChapterIV.SmoothCurve
open Ueda
variable [ChartedSpace (ℂ × ℂ) X] [IsManifold 𝓘(ℂ, ℂ × ℂ) ∞ X]
  {p : Z} {J : Type} {Ω : Set X} {A : System Z J Ω}
open ANNS.ChapterIII.ComplexTangent
open scoped Laplacian
variable {x : X} {U : Set X}

def euclideanChart (x : X) : OpenPartialHomeomorph X (H 2) :=
  (chartAt (ℂ × ℂ) x).transHomeomorph Arc.pair.symm.toHomeomorph

omit [IsManifold 𝓘(ℂ, ℂ × ℂ) ∞ X] in
theorem chart_source (x : X) : x ∈ (euclideanChart x).source :=
  mem_chart_source _ _

theorem chart_holomorphic (x : X) :
    ContMDiffOn 𝓘(ℂ, H 2) 𝓘(ℂ, ℂ × ℂ) ∞ (euclideanChart x).symm (euclideanChart x).target :=
  contMDiffOn_chart_symm.comp Arc.pair.contDiff.contMDiff.contMDiffOn (fun _ h => h)

theorem chart_real (x : X) :
    ContMDiffOn 𝓘(ℝ, H 2) 𝓘(ℝ, ℂ × ℂ) ∞ (euclideanChart x).symm (euclideanChart x).target := by
  let _ := underlying_real X
  exact contMDiffOn_chart_symm.comp
    (Arc.pair.contDiff.restrict_scalars ℝ).contMDiff.contMDiffOn (fun _ h => h)

omit [IsManifold 𝓘(ℂ, ℂ × ℂ) ∞ X] in
theorem chart_line (x : X) (v : H 2) (z : ℂ) :
    (euclideanChart x).symm (ANNS.ChapterIII.Plurisubharmonic.line (euclideanChart x x) v z) =
      line x (Arc.pair v) z := by
  change (chartAt (ℂ × ℂ) x).symm
    (Arc.pair (ANNS.ChapterIII.Plurisubharmonic.line
      (Arc.pair.symm ((chartAt (ℂ × ℂ) x) x)) v z)) = _
  rw [Arc.pair_line,Arc.pair.apply_symm_apply]
  rfl

theorem Strong.disc (h : Strong U φ) (hx : U ∈ 𝓝 x) :
    ∃ (D : Set ℂ) (g : ℂ → X),IsOpen D ∧ 0 ∈ D ∧ g 0 = x ∧
      ContMDiffOn 𝓘(ℂ) 𝓘(ℂ, ℂ × ℂ) ∞ g D ∧ MapsTo g D U ∧
      ∀ z ∈ D,z ≠ 0 → φ x < φ (g z) := by
  let e := euclideanChart x
  have he := chart_source x
  have ht := e.open_target.mem_nhds (e.map_source he)
  let F := φ ∘ e.symm
  have hr : ContDiffAt ℝ 2 F (e x) := by
    have ha : ContMDiffAt 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ) ∞ φ (e.symm (e x)) := by
      rw [e.left_inv he]
      exact h.1.contMDiffAt hx
    exact (ha.comp (e x) ((chart_real x).contMDiffAt ht)).contDiffAt.of_le (by simp)
  have hpos : ∀ v : H 2,v ≠ 0 → 0 < Arc.trace F (e x) v := by
    intro v hv
    have hp := h.2 x (mem_of_mem_nhds hx) (Arc.pair v) (map_ne_zero_iff _ Arc.pair.injective |>.mpr hv)
    have hline : F ∘ ANNS.ChapterIII.Plurisubharmonic.line (e x) v = φ ∘ line x (Arc.pair v) :=
      funext fun z => congrArg φ (chart_line x v z)
    rw [Arc.trace_eq hr,hline]
    unfold levi at hp
    linarith
  obtain ⟨g,hg,h0,hup⟩ := Arc.increasing hr hpos
  have hsrc : Tendsto g (𝓝 0) (𝓝 (e x)) := by
    rw [← h0]
    exact hg.continuous.tendsto _
  have hin : Tendsto (e.symm ∘ g) (𝓝 0) (𝓝 x) := by
    simpa only [e.left_inv he] using (e.continuousAt_symm (e.map_source he)).tendsto.comp hsrc
  obtain ⟨D,hs,hD,hz⟩ := mem_nhds_iff.mp
    (inter_mem (hsrc ht : g ⁻¹' e.target ∈ 𝓝 (0:ℂ)) (inter_mem (hin hx : (e.symm ∘ g) ⁻¹' U ∈ 𝓝 0) hup))
  refine ⟨D,e.symm ∘ g,hD,hz,by rw [Function.comp_apply,h0,e.left_inv he],
    (chart_holomorphic x).comp hg.contMDiff.contMDiffOn (fun _ h => (hs h).1),
    fun _ h => (hs h).2.1,?_⟩
  intro z h hn
  have hh := (hs h).2.2 hn
  change φ (e.symm (e x)) < φ (e.symm (g z)) at hh
  rwa [e.left_inv he] at hh

end
end ANNS.ChapterV
