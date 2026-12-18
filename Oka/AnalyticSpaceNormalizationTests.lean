module

public import Oka.AnalyticSpaceNormalizationMap

/-! A point is normal exactly when the proper image of the normalization commutes with all one-point closed base changes there. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.AnalyticSpace
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf Cartan StalkRing Normalize


namespace Normalization
variable {X : Type} [TopologicalSpace X] {A : Functions X} {p : X}
variable [T2Space X] [LocallyCompactSpace X] [SecondCountableTopology X] (a : Atlas A)

open ProperImage

theorem normal_iff_exact (p : X) : NormalAt A p ↔ ExactAt (map a) p := by
  constructor
  · intro n I
    rw [image_zero,bot_sup_eq]
    apply le_antisymm _ (le_contraction _ _ _)
    intro r hr
    exact normal_contract a n I r ((contraction_iff a I r).mp hr)
  intro t
  apply normal_of_divides a
  intro d _ b u
  let I : Ideal (baseStalk A p) := Ideal.span {d}
  have k : b ∈ ProperImage.contraction (map a) p I := by
    apply (contraction_iff a I b).mpr
    intro w
    unfold I
    rw [Ideal.map_span,Set.image_singleton,
      Ideal.mem_span_singleton]
    exact u w
  rw [t I,image_zero,bot_sup_eq] at k
  exact Ideal.mem_span_singleton.mp k

theorem normal_iff_tests (p : X) :
    NormalAt A p ↔ TestsAt (map a) (proper a) p :=
  (normal_iff_exact a p).trans (tests_iff (proper a) p).symm

theorem normal_iff_closed :
    Normal A ↔ ∀ (D : AnalyticSpace) (i : D ⟶ ofReduced a), ClosedImmersion i →
      IsIso (ProperImage.comparison (FibreProduct.canonical (map a) i) (proper a)) := by
  rw [all_closed_iff,normal_iff_at]
  exact forall_congr' fun p => normal_iff_tests a p

theorem obstruction_at (n : ¬ NormalAt A p) :
    ∃ (D : AnalyticSpace) (_ : Subsingleton D) (i : D ⟶ ofReduced a) (_ : ClosedImmersion i)
      (d : D), i.base d = p ∧
        ¬ IsIso (ProperImage.comparison (FibreProduct.canonical (map a) i) (proper a)) :=
  obstruction (proper a) ((normal_iff_exact a p).not.mp n)
end Normalization
end Oka.Grauert.AnalyticSpace
