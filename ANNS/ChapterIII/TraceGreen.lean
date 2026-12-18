module

public import ANNS.ChapterIII.RealJetTrace

/-! # ANNS III.2.82. Smooth plurisubharmonicity gives the weak trace inequalities on tests supported in the smooth region. -/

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

theorem trace_ibp (v : H n) (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (hk : HasCompactSupport g) :
    (∫ x, f x * traceDir v g x) = ∫ x, traceDir v f x * g x := by
  have h₁ (w : H n) := product_finite hf (grad_smooth w (grad_smooth w hg))
    (grad_compact w (grad_compact w hk))
  have h₂ (w : H n) := product_finite (grad_smooth w (grad_smooth w hf)) hg hk
  simp only [trace_grad v hf,trace_grad v hg,← mul_div_assoc,div_mul_eq_mul_div,mul_add,add_mul]
  rw [integral_div,integral_div,integral_add (h₁ _) (h₁ _),integral_add (h₂ _) (h₂ _),
    ibp_twice _ hf hg hk,ibp_twice _ hf hg hk]

theorem weak_smooth (v : H n) (hf : ContDiff ℝ ∞ f) (ho : IsOpen V) (hp : Psh V (Plane.ofReal f))
    (hg : ContDiff ℝ ∞ g) (hk : HasCompactSupport g) (hs : tsupport g ⊆ V)
    (hn : ∀ x,0 ≤ g x) :
    0 ≤ ∫ x, f x * traceDir v g x := by
  rw [trace_ibp v hf hg hk]
  apply integral_nonneg
  intro x
  by_cases hx : x ∈ tsupport g
  · exact mul_nonneg ((smooth_criterion ho (hf.of_le (by simp)).contDiffOn).mp hp x (hs hx) v) (hn x)
  change 0 ≤ traceDir v f x * g x
  rw [image_eq_zero_of_notMem_tsupport hx,mul_zero]

theorem room_compact {K : Set (H n)} (hk : IsCompact K) (ho : IsOpen U) (hs : K ⊆ U) :
    ∃ V L : Set (H n), ∃ r : ℝ,IsOpen V ∧ K ⊆ V ∧ IsCompact L ∧ L ⊆ U ∧
      0 < r ∧ Room V r L := by
  obtain ⟨D,hd,hk',hd'⟩ := exists_compact_between hk ho hs
  obtain ⟨r,hr,h⟩ := hd.exists_cthickening_subset_open ho hd'
  exact ⟨interior D,_,r,isOpen_interior,hk',hd.cthickening,h,hr,fun x hx y hy ↦
    mem_cthickening_of_dist_le y x r D (interior_subset hx) (mem_closedBall.mp hy)⟩

end ANNS.ChapterIII.Plurisubharmonic.Representation
