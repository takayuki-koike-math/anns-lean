module

public import ANNS.ChapterIII.CoordinateElimination

/-! # ANNS III.2.114. The Dolbeault–Grothendieck lemma on open sets of complex coordinate space -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 900000
set_option synthInstance.maxHeartbeats 210000

namespace ANNS.ChapterIII.LocalDolbeault

open MeasureTheory Metric TopologicalSpace Function Filter Set ComplexTangent Bidegree
open scoped Topology ContDiff Convolution ComplexConjugate Classical TensorProduct
open ANNS.ChapterII.CauchyOperator OneOne Wirtinger

variable {n p q : ℕ} {Ω U V : Opens (H n)}
    {x y z : H n} {f g : H n → ℂ} {i j : Fin n}

open Plurisubharmonic.PotentialCurrent

/-- The same neighborhood works for the full vector of coefficients in a frame. -/
theorem current_local_exact (hx : x ∈ Ω) :
    ∃ V : Opens (H n),x ∈ V ∧ ∃ h : V ≤ Ω,
      ∀ ⦃p q : ℕ⦄,∀ u ∈ forms (Current Ω) n p (q+1),onCurrents Ω .anti u = 0 →
        ∃ v ∈ forms (Current V) n p q,onCurrents V .anti v = restrict h u :=
  (distributionComplex n).local_exact hx

abbrev restrictSmooth (h : V ≤ Ω) := (smoothComplex n).restrict h

theorem evaluate_restrict (he : V ≤ Ω) (u : Field (Scalar Ω) n) (hx : x ∈ V) :
    evaluate V x (restrictSmooth he u) = evaluate Ω x u := by
  induction u using TensorProduct.inductionOn with
  | tmul a v =>
    change evaluate V x (regionMap he a ⊗ₜ[ℂ] v) = _
    rw [evaluate_basic,evaluate_basic,(regionMap_eq he a hx).self_of_nhds]
  | add u w hu hw => rw [map_add,map_add,map_add,hu,hw]

theorem smooth_local_exact (hx : x ∈ Ω) :
    ∃ V : Opens (H n),x ∈ V ∧ ∃ h : V ≤ Ω,
      ∀ ⦃p q : ℕ⦄,∀ u ∈ forms (Scalar Ω) n p (q+1),onForms Ω .anti u = 0 →
        ∃ v ∈ forms (Scalar V) n p q,onForms V .anti v = restrictSmooth h u :=
  (smoothComplex n).local_exact hx

end ANNS.ChapterIII.LocalDolbeault
