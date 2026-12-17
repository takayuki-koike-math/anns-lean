module

public import ANNS.ChapterIII.GraphRemainder

/-! # ANNS III.1.14. Polynomial normal form, with the stated quadratic and cubic remainders -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 570000

namespace ANNS.ChapterIII.Hypersurface

open Complex
open scoped ComplexConjugate Classical

open Matrix ComplexTangent
open scoped Matrix ComplexOrder

open OneOne Wirtinger Asymptotics Filter Set Metric
open scoped Topology ContDiff

open Levi Defining

variable {m : ℕ} {ρ : H (m+1) → ℝ} {x : H (m+1)} {M : Set (H (m+1))} {r : Fin m → ℝ}

/-- The coordinates of III.1.14, indexed from zero. The last index is m.
No positivity of the Levi form is assumed, and m may be zero. -/
structure NormalForm (M : Set (H (m+1))) (ρ : H (m+1) → ℝ) (x : H (m+1))
    (r : Fin m → ℝ) (U : unitaryGroup (Fin (m+1)) ℂ) (τ : ℝ)
    (b : Fin (m+1) → Mat (m+1)) (Φ : OpenPartialHomeomorph (H (m+1)) (H (m+1)))
    (R : Base m → ℝ) : Prop where
  pos : 0 < τ
  coordinates : ∀ (w : H (m+1)) (i : Fin (m+1)),
    Φ w i = x i + (∑ j : Fin m, U.val i j.castSucc * w j.castSucc) +
      τ * U.val i (Fin.last m) * w (Fin.last m) +
      ∑ p, ∑ q, b i p q * w p * w q
  source : 0 ∈ Φ.source
  center : Φ 0 = x
  holomorphic : AnalyticOnNhd ℂ Φ Φ.source
  inverse : AnalyticOnNhd ℂ Φ.symm Φ.target
  smooth : ContDiffOn ℝ ∞ Φ Φ.source
  smoothInverse : ContDiffOn ℝ ∞ Φ.symm Φ.target
  equation : Formula103 M ρ x r Φ R

theorem lemma_1_14 (hr : Defines M 2 ρ x) (he : IsEigenlist ρ x r) :
    ∃ U τ b Φ R, NormalForm M ρ x r U τ b Φ R := by
  obtain ⟨A⟩ := adapted_exists (Filter.Eventually.self_of_nhds hr.regularity) he
  obtain ⟨Φ,hΦ,hs,hx,hf,hg⟩ := A.chart_inverse
  obtain ⟨R,hR⟩ := A.formula_103 hr
  refine ⟨A.U,A.τ,fun i ↦ Matrix.of fun j k ↦ (1/2:ℂ) * A.B (e j) (e k) i,Φ,R,
    A.pos,?_,hs,hx,hf,hg,?_,?_,?_⟩
  · intro w i
    rw [hΦ]
    exact A.chart_coordinates w i
  · exact fun w hw ↦ ((hf w hw).contDiffAt.restrict_scalars ℝ).contDiffWithinAt
  · exact fun w hw ↦ ((hg w hw).contDiffAt.restrict_scalars ℝ).contDiffWithinAt
  · rw [hΦ];exact hR

theorem lemma_1_14_exists (hr : Defines M 2 ρ x) :
    ∃ r : Fin m → ℝ, IsEigenlist ρ x r ∧ ∃ U τ b Φ R, NormalForm M ρ x r U τ b Φ R := by
  obtain ⟨r,he⟩ := eigenlist_exists hr
  exact ⟨r,he,lemma_1_14 hr he⟩

end ANNS.ChapterIII.Hypersurface
