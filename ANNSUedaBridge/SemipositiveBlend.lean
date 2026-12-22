module

public import ANNSUeda.ChapterV.CurveFlatMetric
public import ANNS.ChapterIII.SmoothStrictMaximum
public import ANNS.ChapterIII.JensenFinite

/-! # ANNS V.2.1. A regularized maximum preserves smooth psh weights in any chart model. -/

@[expose] public section
open Set Filter Function
open scoped Topology Manifold ContDiff Classical
open ANNS.ChapterIII ANNS.ChapterIII.Plurisubharmonic
namespace ANNS.ChapterV.DiscWeights
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 220000
set_option maxRecDepth 4600
variable {X : Type} [TopologicalSpace X]
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [ChartedSpace E X]
    {Z : Set X} {J : Type} {D : Divisor E Z J}
    {U V W : Set X} {x : X} {u v : X → ℝ} {c : ℝ}
local notation "Iₑ" => 𝓘(ℂ,E)
local notation "Iᵣ" => 𝓘(ℝ,E)

/-- On disc tests it is useful to retain the affine lines, allowing
Jensen's inequality of III.2.85 to be applied with target ℂ. -/
theorem On.on_plane {f : X → WithBot ℝ} (hf : On E U f)
    {T : Set ℂ} (ho : IsOpen T) {d : ℂ → X}
    (hd : ContMDiffOn 𝓘(ℂ) Iₑ ∞ d T) (hm : MapsTo d T U) :
    Plurisubharmonic.Psh T (f ∘ d) := by
  refine ⟨hf.upper.comp hd.continuousOn hm,?_⟩
  intro z w _
  let l := Plurisubharmonic.line z w
  have hl : ContMDiff 𝓘(ℂ) 𝓘(ℂ) ∞ l :=
    fun a => ((line_analytic z w a).contDiffAt (n := ∞)).contMDiffAt
  exact hf.disc (l ⁻¹' T) (ho.preimage (line_cont z w)) (d ∘ l)
    (hd.comp hl.contMDiffOn (mapsTo_preimage _ _)) (fun _ h => hm h)

open InnerProductSpace in
theorem On.constant (c : ℝ) : On E U (Plane.ofReal (fun _ => c)) := by
  apply on_harmonic (u := fun _ => c) continuousOn_const
  intro d z _ _
  change HarmonicAt (fun _ : ℂ => c) z
  exact harmonicAt_const c

open Cartan.Smoothing
def cap (u : X → ℝ) (c : ℝ) : X → ℝ := fun x => kernelOne.regularized (u x,c)

theorem On.cap (h : On E U (Plane.ofReal u)) (hc : ContinuousOn u U) (c : ℝ) :
    On E U (Plane.ofReal (cap u c)) := by
  refine ⟨Plane.upper_iff.mpr (kernelOne.contDiff_regularized.continuous.comp_continuousOn
    (hc.prodMk continuousOn_const)).upperSemicontinuousOn,?_⟩
  intro T ho d hd hm
  let g : Fin 2 → ℂ → ℝ := ![u ∘ d,fun _ => c]
  have hg : ∀ i, Plurisubharmonic.Psh T (Plane.ofReal (g i)) := by
    intro i
    fin_cases i
    · exact h.on_plane ho hd hm
    exact (On.constant c).on_plane ho hd hm
  have ht := Jensen.real_comp ho hg (Chain.reg_convex kernelOne) (Chain.reg_mono kernelOne)
  have hr := ht.slice 0 1 one_ne_zero
  rw [show Plurisubharmonic.line (0 : ℂ) 1 = id from by ext a; simp [Plurisubharmonic.line],
    comp_id,preimage_id] at hr
  exact hr

end
end ANNS.ChapterV.DiscWeights
