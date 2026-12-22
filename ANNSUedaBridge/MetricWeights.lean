module

public import ANNSUedaBridge.WeightedSup

/-! # ANNS IV.3.5–9. Continuous positive metrics and bounded real weights on a compact base -/

@[expose] public section
open Set Function TopologicalSpace Filter Topology
namespace ANNS.ChapterIV.JetTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 620000
set_option synthInstance.maxHeartbeats 270000
set_option Elab.async false
open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
namespace Best.Flat
set_option maxRecDepth 6200
open ANNS.ChapterII OrderedCech OrderedCech.Comparison OrderedCech.TopologicalComparison
open ANNS.ChapterIII ANNS.ChapterIII.FiberExpansion
open UedaEstimate UedaEstimate.Cech
open ComplexGeometry Sharp
open scoped Topology
attribute [local instance] OrderedCech.has_ext
variable {X : TopCat.{0}} {I : Type} {U : I → Opens X}
variable {a : Edges U Torus} {f : I → X → ℂ} {g : I → I → X → ℂ} {n : ℕ}
variable (B : Atlas X)

variable {v w : X → ℝ} {R : ℝ}

/-- Ratio of the two length norms. In squared Hermitian norms the
comparison constant is R². -/
structure Comparable (w : X → ℝ) (R : ℝ) : Prop where
  one : 1 ≤ R
  pos : ∀ x, 0 < w x
  upper : ∀ x,w x ≤ R
  lower : ∀ x,1 ≤ R * w x

theorem of_continuous [CompactSpace X] (hw : Continuous w) (p : ∀ x,0 < w x) :
    ∃ R,Comparable w R := by
  obtain ⟨K,k⟩ := isCompact_univ.bddAbove_image hw.continuousOn
  obtain ⟨L,l⟩ := isCompact_univ.bddAbove_image
    (hw.inv₀ (fun x => (p x).ne')).continuousOn
  refine ⟨max 1 (max K L),le_max_left _ _,p,?_,?_⟩
  · intro x
    exact (show w x ≤ K from k ⟨x,mem_univ _,rfl⟩).trans
      ((le_max_left _ _).trans (le_max_right _ _))
  intro x
  apply (div_le_iff₀ (p x)).mp
  rw [one_div]
  exact (show (w x)⁻¹ ≤ L from l ⟨x,mem_univ _,rfl⟩).trans
    ((le_max_right _ _).trans (le_max_right _ _))

theorem of_bounded_weight {f : X → ℝ} {K : ℝ} (k : 0 ≤ K) (h : ∀ x, |f x| ≤ K) :
    Comparable (fun x => Real.exp (f x)) (Real.exp K) := by
  refine ⟨Real.one_le_exp_iff.mpr k,fun _ => Real.exp_pos _,
    fun x => Real.exp_le_exp.mpr (le_trans (le_abs_self _) (h x)),?_⟩
  intro x
  rw [← Real.exp_add,Real.one_le_exp_iff]
  exact neg_le_iff_add_nonneg.mp (neg_le_abs (f x) |>.trans (h x))

theorem from_squared {D : ℝ} (d : 1 ≤ D) (p : ∀ x,0 < w x)
    (u : ∀ x,w x^2 ≤ D) (l : ∀ x,1 ≤ D * (w x)^2) :
    Comparable w (Real.sqrt D) := by
  refine ⟨Real.one_le_sqrt.mpr d,p,fun x => Real.le_sqrt (p x).le (zero_le_one.trans d) |>.mpr (u x),?_⟩
  intro x
  have b := Real.one_le_sqrt.mpr (l x)
  rwa [Real.sqrt_mul (zero_le_one.trans d),Real.sqrt_sq (p x).le] at b

variable (e : Comparable w R)
include e

theorem weighted_above (a : Edges U Torus) (n : ℕ) :
    (problem B a n).Comparison (problemWith B w a n) (R^n) := by
  rw [← one_metric]
  exact comparison B e.one
    (fun x => by simpa only [abs_of_pos (e.pos x),abs_one,mul_one] using e.upper x)
    (fun x => by simpa only [abs_of_pos (e.pos x),abs_one] using e.lower x) a n

theorem weighted_below (a : Edges U Torus) (n : ℕ) :
    (problemWith B w a n).Comparison (problem B a n) (R^n) := by
  rw [← one_metric]
  exact comparison B e.one
    (fun x => by simpa only [abs_of_pos (e.pos x),abs_one] using e.lower x)
    (fun x => by simpa only [abs_of_pos (e.pos x),abs_one,mul_one] using e.upper x) a n

end Best.Flat
end
end ANNS.ChapterIV.JetTopology
