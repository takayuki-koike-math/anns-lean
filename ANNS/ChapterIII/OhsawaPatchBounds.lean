module

public import ANNS.ChapterIII.OhsawaEndTrace

/-! # ANNS III.2.193(i). Bounding the cutoff function and its trace on the transition region. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 220000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
namespace ANNS.ChapterIII.Ohsawa.Hartogs

set_option maxRecDepth 4500
set_option backward.defeqAttrib.useBackward true
open ComplexTangent ComplexGeometry Filter Set Function
open OneOne Hypersurface Defining Jet Plurisubharmonic Plurisubharmonic.Chain
open HolBundle HolBundle.Presentation Hodge
open scoped ContDiff Manifold Topology ComplexOrder ComplexConjugate Matrix
variable {n : ℕ} {X : Type} [TopologicalSpace X] {A : Atlas X} {b : A.Pure n}
variable {G M N : OneOne.Mat n} (g : Fundamental.Metric b)
variable {x : X} {ψ φ : X → ℝ} {t q : ℝ} {K : Set X}
open QConvexity.Flatten
variable {a r c : ℝ}

def cap (t r : ℝ) (φ ψ : X → ℝ) := (interiorCut t r ∘ φ) * ψ

theorem cap_smooth (d : A.RealCOn ∞ φ univ) (s : A.RealCOn ∞ ψ univ) (t r : ℝ) :
    A.RealCOn ∞ (cap t r φ ψ) univ := real_mul (real_post d (interior_smooth t r)) s

theorem cap_left (d : A.RealCOn ∞ φ univ) (w : t < r) (v : φ x < t) (ψ : X → ℝ) :
    cap t r φ ψ =ᶠ[𝓝 x] ψ := by
  filter_upwards [(real_cont d).continuousAt.eventually (gt_mem_nhds v)] with y hy
  simp only [cap,Pi.mul_apply,Function.comp_apply,cut_inside w hy,one_mul]

theorem cap_right (d : A.RealCOn ∞ φ univ) (w : t < r) (v : r < φ x) (ψ : X → ℝ) :
    cap t r φ ψ =ᶠ[𝓝 x] (fun _ => 0) := by
  filter_upwards [(real_cont d).continuousAt.eventually (lt_mem_nhds v)] with y hy
  simp only [cap,Pi.mul_apply,Function.comp_apply,cut_outside w hy,zero_mul]

theorem cap_bounds (d : A.RealCOn ∞ φ univ) (s : A.RealCOn ∞ ψ univ) (w : t < r)
    (k : IsCompact {x | φ x ≤ r}) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ x, |cap t r φ ψ x| ≤ B ∧ |traceLevi g (cap t r φ ψ) x| ≤ B := by
  have sc := cap_smooth d s t r
  obtain ⟨M,m⟩ := k.exists_bound_of_continuousOn (real_cont sc).continuousOn
  obtain ⟨N,l⟩ := k.exists_bound_of_continuousOn (trace_continuous g sc).continuousOn
  have u := le_max_left (0 : ℝ) (max M N)
  refine ⟨_,u,fun x => ?_⟩
  by_cases h : φ x ≤ r
  · rw [← Real.norm_eq_abs,← Real.norm_eq_abs]
    exact ⟨(m x h).trans ((le_max_left _ _).trans (le_max_right _ _)),
      (l x h).trans ((le_max_right _ _).trans (le_max_right _ _))⟩
  have e := cap_right d w (lt_of_not_ge h) ψ
  rw [trace_local g e,trace_zero,e.self_of_nhds,abs_zero]
  exact ⟨u,u⟩

end ANNS.ChapterIII.Ohsawa.Hartogs
