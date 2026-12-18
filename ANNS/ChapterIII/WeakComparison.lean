module

public import ANNS.ChapterIII.SmoothingLimit
public import ANNS.ChapterIII.KernelMonotone

/-! # ANNS III.2.82. Monotone convolution from positivity using a second smoothing and a limit at a continuous function. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1350000
set_option synthInstance.maxHeartbeats 210000
namespace ANNS.ChapterIII.Plurisubharmonic.Representation

open Real Metric MeasureTheory Filter Set
open scoped Topology ContDiff Classical

open MeasureTheory Metric Function ComplexTangent Bidegree TopologicalSpace CompactlySupportedContinuousMap
open scoped Topology ENNReal ContDiff CompactlySupported ComplexOrder ComplexConjugate

open Positivity OneOne Levi Hypersurface Jet MeasureCoefficients TensorProduct Complex
open scoped TensorProduct

variable {n : ℕ} {Ω : Opens (H n)} {f : H n → ℝ} {x v : H n}

open Mollifier
open scoped Convolution
variable {s t r : ℝ} {g : H n → ℝ} {u : H n → WithBot ℝ} {V U : Set (H n)}

theorem continuous_radius (hg : Continuous g) (hp : Psh V (Plane.ofReal g))
    (hs : 0 < s) (hst : s ≤ t) (h : closedBall x t ⊆ V) :
    smooth s g x ≤ smooth t g x := by
  obtain ⟨b,hb⟩ := (isCompact_closedBall x t).bddBelow_image hg.continuousOn
  have he : EqOn (cut b (Plane.ofReal g)) g (closedBall x t) := by
    intro y hy
    rw [cut_coeff (h := Plane.ofReal g) (a := g y) (x := y) rfl,
      max_eq_right (hb (mem_image_of_mem _ hy))]
  have hh := smooth_radius hp hs hst h b
  rwa [smooth_eqOn hs (he.mono (closedBall_subset_closedBall hst)),
    smooth_eqOn (hs.trans_le hst) he] at hh

theorem weak_radius (hg : LocallyIntegrable g volume)
    (hp : ∀ d : ℝ,0 < d → d ≤ r → Psh V (Plane.ofReal (smooth d g))) (hr : 0 < r)
    (hs : 0 < s) (hst : s ≤ t) (h : closedBall x t ⊆ V) :
    smooth s g x ≤ smooth t g x := by
  apply le_of_tendsto_of_tendsto (commute_limit hg hs x) (commute_limit hg (hs.trans_le hst) x)
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hr)] with d hd hd'
  exact continuous_radius (smooth_contDiff hd hg).continuous (hp d hd (le_of_lt hd')) hs hst h

theorem local_rep (hf : LocallyIntegrableOn f Ω volume) (hp : nonnegativeTrace Ω f)
    (hx : x ∈ Ω) :
    ∃ V : Set (H n), IsOpen V ∧ x ∈ V ∧ V ⊆ Ω ∧ ∃ u,RepOn V f u := by
  obtain ⟨r,hr,hs,g,hg,he,hu⟩ := local_data hf hp hx
  have h := nested (s := r) (t := r) (r := 2*r) x (by linarith)
  refine ⟨_,isOpen_ball,mem_ball_self hr,hs,_,decreasing_rep hg isOpen_ball hr
    (fun s h₀ h₁ ↦ (hu s h₀ h₁).mono (h.subset hr.le)) ?_ he⟩
  exact fun y hy _ _ h₀ h₁ h₂ ↦ weak_radius hg hu hr h₀ h₁ (h.mono h₂ y hy)

theorem weak_iff (hf : LocallyIntegrableOn f Ω volume) :
    nonnegativeTrace Ω f ↔ ∃ u, RepOn Ω f u := by
  refine ⟨fun h ↦ glue (fun _ hx ↦ local_rep hf h hx),?_⟩
  rintro ⟨u,h⟩
  exact weak_of_psh hf h.psh h.ae

theorem proposition_2_82 (hn : 1 ≤ n) (hf : LocallyIntegrableOn f Ω volume) :
    semipositiveHessian Ω f hn ↔ ∃ u, RepOn Ω f u ∧
      ∀ w, RepOn Ω f w → EqOn u w Ω := by
  rw [current_criterion hf hn,weak_iff hf]
  exact ⟨fun ⟨u,h⟩ ↦ ⟨u,h,fun _ h' ↦ h.unique h' Ω.isOpen⟩,fun ⟨u,h,_⟩ ↦ ⟨u,h⟩⟩

end ANNS.ChapterIII.Plurisubharmonic.Representation
