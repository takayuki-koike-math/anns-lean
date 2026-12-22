module

public import ANNSUeda.ChapterV.DiscLevi
public import ANNSUeda.ChapterV.NoContact
public import ANNS.ChapterIII.SubharmonicLaplacian

/-! # ANNS V.4.6. Equivalence between smooth disc tests and pointwise Levi semipositivity. -/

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
open ANNS.ChapterIII
open scoped Laplacian
open Jet Cartan.Boundary
local notation "E" => ℂ × ℂ
local notation "I₂" => 𝓘(ℂ, ℂ × ℂ)
variable {D : Set ℂ} {g : ℂ → X} {z : ℂ} {U : Set X}

open ANNS.ChapterIII.Plurisubharmonic.Plane

omit [IsManifold I₂ ∞ X] in
theorem disc_smooth (hu : SmoothAt u (g z)) (hg : ContMDiffAt 𝓘(ℂ) I₂ ∞ g z) :
    ContDiffAt ℝ 2 (u ∘ g) z := by
  have hr : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ,E) ∞ g z := by
    rw [contMDiffAt_iff] at hg ⊢
    exact ⟨hg.1,ContDiffWithinAt.restrict_scalars ℝ hg.2⟩
  exact (hu.comp z hr).contDiffAt.of_le (by simp)

theorem psh_iff_levi (ho : IsOpen U) (hu : SmoothOn u U) :
    Psh U u ↔ ∀ x ∈ U,∀ v : E,0 ≤ levi u x v := by
  constructor
  · intro h x hx w
    obtain ⟨D,hD,h0,hm,hd,_⟩ := line_disc w (ho.mem_nhds hx)
    have hs : ContDiffOn ℝ 2 (u ∘ line x w) D :=
      fun z hz => (disc_smooth (hu.contMDiffAt (ho.mem_nhds (hm hz)))
        (hd.contMDiffAt (hD.mem_nhds hz))).contDiffWithinAt
    exact div_nonneg ((criterion hD hs).mp (h.disc D hD _ hd hm) 0 h0) (by norm_num)
  · intro h
    refine ⟨upper_iff.mpr hu.continuousOn.upperSemicontinuousOn,?_⟩
    intro D hD g hg hm
    have hs : ContDiffOn ℝ 2 (u ∘ g) D :=
      fun z hz => (disc_smooth (hu.contMDiffAt (ho.mem_nhds (hm hz)))
        (hg.contMDiffAt (hD.mem_nhds hz))).contDiffWithinAt
    apply (criterion hD hs).mpr
    intro z hz
    have hl := disc_laplacian (hu.contMDiffAt (ho.mem_nhds (hm hz)))
      (hg.contMDiffAt (hD.mem_nhds hz))
    have h' := h (g z) (hm hz) (discVelocity g z)
    rw [← hl] at h'
    linarith

omit [IsManifold I₂ ∞ X] in
theorem levi_zero (x : X) (u : X → ℝ) : levi u x 0 = 0 := by
  have hg : u ∘ line x 0 = fun _ => u x := by
    funext z
    simp only [Function.comp_apply,line,smul_zero,add_zero]
    rw [(chartAt E x).left_inv (mem_chart_source _ _)]
  rw [levi,hg,laplacian_pair]
  simp [sndD]

theorem Strong.psh (h : Strong U u) (ho : IsOpen U) : Psh U u := by
  apply (psh_iff_levi ho h.1).mpr
  intro x hx v
  by_cases hv : v = 0
  · rw [hv,levi_zero]
  exact (h.2 x hx v hv).le

theorem Negative.not_psh (h : Negative U u) (ho : IsOpen U) (hne : U.Nonempty) :
    ¬ Psh U u := by
  obtain ⟨x,hx⟩ := hne
  obtain ⟨v,hv⟩ := h.2 x hx
  intro h'
  exact hv.not_ge ((psh_iff_levi ho h.1).mp h' x hx v)

end
end ANNS.ChapterV
