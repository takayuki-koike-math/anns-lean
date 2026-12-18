module

public import ANNS.ChapterIII.StrictCutoff

/-! # ANNS III.2.85. The compactly supported perturbation criterion on Hausdorff manifolds, also in native ContMDiff notation. -/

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

open ANNS.ChapterIII.Pluriharmonic
open scoped ComplexConjugate

variable {A : Atlas X} {B : Atlas Y} {F : X → Y} {a : Chart X} {b : Chart Y}
  {x : X} {f g : X → ℂ} {h : Y → ℂ} {U V : Set X}

open Plurisubharmonic Metric

variable {u w : X → WithBot ℝ} {v : Y → WithBot ℝ} {d : Chart X} {r : X → ℝ}

open Plurisubharmonic.Strict

theorem definition_2_85 :
    A.StrictPshOn u U ↔ A.PshOn u U ∧ ∀ x ∈ U, ∃ a : Chart X, A.Admits a ∧
      x ∈ a.e.source ∧ StrictAt (u ∘ a.e.symm) (a.e x) := by
  exact ⟨fun h ↦ ⟨h.psh,fun y hy ↦ ⟨_,A.admits_chart y,A.mem y,h _ hy⟩⟩,fun h y hy ↦ by
    obtain ⟨b,hb,hs,hp⟩ := h.2 y hy
    exact (strict_chart_iff hb hs).mpr hp⟩

theorem strict_perturb_iff [T2Space X] (ho : IsOpen U) :
    A.StrictPshOn u U ↔ ∀ r : X → ℝ, A.RealCOn ∞ r univ → HasCompactSupport r →
      tsupport r ⊆ U → ∀ᶠ t in 𝓝 (0 : ℝ), A.PshOn (perturb u r t) U := by
  constructor
  · intro h r hr hc hs
    refine h.perturb_compact (fun y _ ↦ ?_) hc hs
    have hy : RealCIn (A.chart y) ∞ r y := hr y trivial
    exact ContDiffAt.of_le hy (show (2:ℕ∞ω) ≤ ∞ by simp)
  intro h x hx
  let a := A.chart x
  obtain ⟨q,hq,hc,hs,he⟩ := smooth_cutoff (A.admits_chart x) (A.mem x) ho hx smooth_square
  obtain ⟨δ,hδ,ht⟩ := Metric.mem_nhds_iff.mp (h q hq hc hs)
  have hm : -(δ/2) ∈ ball (0:ℝ) δ := by
    rw [mem_ball,Real.dist_eq,sub_zero,abs_neg,abs_of_pos (half_pos hδ)]
    linarith
  obtain ⟨D,hd,hy,hp⟩ := ht hm x hx
  obtain ⟨V,hv,hV,hx'⟩ := _root_.mem_nhds_iff.mp he
  refine ⟨D ∩ V,hd.inter hV,⟨hy,hx'⟩,δ/2,half_pos hδ,?_⟩
  apply (hp.mono inter_subset_left).congr (hd.inter hV)
  intro z hz
  have hz' : q (a.e.symm z) = square z := hv hz.2
  change perturb u q (-(δ/2)) (a.e.symm z) = shift (u ∘ a.e.symm) (-((δ/2) • square)) z
  simp [perturb,hz',shift_apply]

theorem Pure.strict_perturb_iff [T2Space X] (h : A.Pure n) :
    letI := h.charted
    A.StrictPshOn u univ ↔ ∀ r : X → ℝ, ContMDiff 𝓘(ℝ,H n) 𝓘(ℝ,ℝ) ∞ r →
      HasCompactSupport r → ∀ᶠ t in 𝓝 (0 : ℝ), A.PshOn (perturb u r t) univ := by
  let := h.charted
  rw [Atlas.strict_perturb_iff isOpen_univ]
  exact ⟨fun g r hr hc ↦ g r ((h.realCOn_iff).mpr hr) hc (subset_univ _),
    fun g r hr hc _ ↦ g r ((h.realCOn_iff).mp hr) hc⟩

end Atlas

end ANNS.ChapterIII.ComplexGeometry
