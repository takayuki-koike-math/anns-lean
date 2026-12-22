module

public import ANNS.ChapterIII.OhsawaTraceLocal

/-! # ANNS III.2.193(i). Flattening a bounded-above collar potential without losing a uniform trace on the end. -/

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

def EndTrace : Prop :=
  ∃ (φ : X → ℝ) (a r M c : ℝ), A.RealCOn ∞ φ univ ∧ (∀ x, φ x ≤ M) ∧
    a < r ∧ IsCompact {x | φ x ≤ r} ∧ 0 < c ∧ ∀ x, a < φ x → c ≤ traceLevi g φ x

theorem flatten_nonneg (d : A.RealCOn ∞ φ univ) (p : 0 < c)
    (e : ∀ x, a < φ x → c ≤ traceLevi g φ x) (x : X) :
    0 ≤ traceLevi g (QConvexity.Flatten.cut a ∘ φ) x := by
  rw [trace_comp g d ((smooth a).contDiffAt.of_le (by simp))]
  by_cases j : a < φ x
  · exact add_nonneg (mul_nonneg (first_nonneg _ _) (p.le.trans (e x j)))
      (mul_nonneg (second_nonneg _ _) (firstTrace_nonneg g x _))
  rw [first_zero (not_lt.mp j),second_zero (not_lt.mp j),zero_mul,zero_mul,add_zero]

theorem flatten_lower (d : A.RealCOn ∞ φ univ) (p : 0 < c)
    (e : ∀ x, a < φ x → c ≤ traceLevi g φ x) (u : a < t) (v : t ≤ φ x) :
    deriv (QConvexity.Flatten.cut a) t * c ≤ traceLevi g (QConvexity.Flatten.cut a ∘ φ) x := by
  rw [trace_comp g d ((smooth a).contDiffAt.of_le (by simp))]
  have i := (convex a).monotoneOn_deriv
    (fun _ _ => (smooth a).differentiable (by simp) _) (mem_univ _) (mem_univ _) v
  exact (mul_le_mul i (e x (u.trans_le v)) p.le (first_nonneg _ _)).trans
    (le_add_of_nonneg_right (mul_nonneg (second_nonneg _ _) (firstTrace_nonneg g x _)))

def interiorCut (t r s : ℝ) := Real.smoothTransition ((r-s)/(r-t))

theorem interior_smooth (t r : ℝ) : ContDiff ℝ ∞ (interiorCut t r) :=
  (Real.smoothTransition.contDiff (n:=⊤)).comp
    ((contDiff_const.sub contDiff_id).div_const _)

theorem cut_inside (w : t < r) (v : q < t) : interiorCut t r q = 1 :=
  Real.smoothTransition.one_of_one_le ((one_le_div (sub_pos.mpr w)).mpr
    (sub_le_sub_left v.le _))

theorem cut_outside (w : t < r) (v : r < q) : interiorCut t r q = 0 :=
  Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg
    (sub_nonpos.mpr v.le) (sub_nonneg.mpr w.le))

end ANNS.ChapterIII.Ohsawa.Hartogs

