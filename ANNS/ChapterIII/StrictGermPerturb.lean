module

public import ANNS.ChapterIII.StrictHessian

/-! # ANNS III.2.85. A single window for all sufficiently small perturbations of one germ. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1350000
set_option synthInstance.maxHeartbeats 210000
namespace ANNS.ChapterIII.Plurisubharmonic.Strict

open ANNS.OneVariable Real Metric MeasureTheory Filter Set
open scoped Topology ContDiff Classical

open OneOne Hypersurface Levi Jet ComplexTangent Wirtinger Pluriharmonic
open scoped ComplexOrder ComplexConjugate Matrix

variable {m n : ℕ} {U V : Set (H n)} {W : Set (H m)} {x y v : H n}
  {f g : H n → ℝ} {u w : H n → WithBot ℝ} {s t r ε : ℝ}

theorem StrictAt.perturb (hu : StrictAt u x) (hg : ContDiffAt ℝ 2 g x) :
    ∃ V : Set (H n),IsOpen V ∧ x ∈ V ∧ ∃ δ : ℝ,0 < δ ∧
      ∀ t : ℝ, |t| < δ → Psh V (shift u (t • g)) := by
  obtain ⟨D,hd,hy,ε,he,hp⟩ := hu
  obtain ⟨T,ht,hx,hg'⟩ := c2_near hg
  have hc : ContDiffOn ℝ 2 (ε • square (n := n)) T := smul_on square_c2.contDiffOn _
  have hε : (matrix (ε • square) x).PosDef := by
    rw [matrix_smul square_c2.contDiffAt]
    exact (square_positive _).smul he
  obtain ⟨V,hv,hx',_,δ,hδ,hm⟩ := small_perturb ht hc hg' hx hε
  refine ⟨D ∩ V,hd.inter hv,⟨hy,hx'⟩,δ,hδ,fun t h ↦ ?_⟩
  have ht' := hm (-t) (by rwa [abs_neg])
  have e : Psh (D ∩ V) (shift (shift u (-(ε • square))) (ε • square - (-t) • g)) :=
    (hp.mono inter_subset_left).add (ht'.mono inter_subset_right) (hd.inter hv)
  rwa [shift_twice,neg_smul,sub_neg_eq_add,neg_add_cancel_left] at e

end ANNS.ChapterIII.Plurisubharmonic.Strict
