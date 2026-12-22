module

public import ANNSUeda.ChapterV.CurveMetric
public import ANNSUeda.ChapterV.DiscCriterion

/-! # ANNS V.4.4. Pluriharmonic logarithms of holomorphic units in ordinary charts. -/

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

open DiscWeights
open scoped Laplacian
open ANNS.ChapterIII.Plurisubharmonic
variable {U : Set X} {w : X → ℂ} {x : X}
local notation "E" => ℂ × ℂ

omit [IsManifold 𝓘(ℂ,E) ∞ X] in
theorem smooth_logSq (h : ContMDiffAt 𝓘(ℂ,E) 𝓘(ℂ) ∞ w x) (hn : w x ≠ 0) :
    SmoothAt (fun y => logSq (w y)) x := by
  have hl : ContDiffAt ℝ ∞ Real.log ‖w x‖ := Real.contDiffAt_log.mpr (norm_ne_zero_iff.mpr hn)
  have hs := (contMDiffAt_iff_contDiffAt.mpr hl).comp x (norm_smooth h hn)
  exact hs.add hs

omit [IsManifold 𝓘(ℂ,E) ∞ X] in
theorem psh_logSq (ho : IsOpen U)
    (h : ContMDiffOn 𝓘(ℂ,E) 𝓘(ℂ) ∞ w U) (hn : ∀ x ∈ U,w x ≠ 0) :
    Psh U (fun y => logSq (w y)) ∧ Psh U (fun y => -logSq (w y)) := by
  have hh := on_logAbs ho h
  refine ⟨disc_weights_iff.mp ?_,disc_weights_iff.mp (on_correction ho h hn)⟩
  apply On.local_of_eq
  intro y hy
  refine ⟨U,_,ho,hy,hh.add hh,?_⟩
  intro z hz
  simp [logSq,logAbs,ANNS.ChapterIII.Hartogs.scaledLog,hn z hz]

theorem flat_logSq (ho : IsOpen U)
    (h : ContMDiffOn 𝓘(ℂ,E) 𝓘(ℂ) ∞ w U) (hn : ∀ x ∈ U,w x ≠ 0) :
    SmoothOn (fun y => logSq (w y)) U ∧ ∀ x ∈ U,∀ v : E,levi (fun y => logSq (w y)) x v = 0 := by
  have hs : SmoothOn (fun y => logSq (w y)) U :=
    fun y hy => (smooth_logSq (h.contMDiffAt (ho.mem_nhds hy)) (hn y hy)).contMDiffWithinAt
  obtain ⟨hp,hp'⟩ := psh_logSq ho h hn
  refine ⟨hs,?_⟩
  intro x hx v
  have hl := (psh_iff_levi ho hs).mp hp x hx v
  have hr := (psh_iff_levi ho hs.neg).mp hp' x hx v
  change 0 ≤ Δ (-(fun z => logSq (w (line x v z)))) 0 / 4 at hr
  rw [InnerProductSpace.laplacian_neg,Pi.neg_apply,neg_div] at hr
  exact le_antisymm (neg_nonneg.mp hr) hl

end
end ANNS.ChapterV
