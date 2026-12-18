module

public import ANNS.ChapterIII.SimplePointManifold
public import ANNS.ChapterIII.InfinitesimalSection
public import ANNS.ChapterIII.DualPolynomial

/-! # ANNS III.2.31(ii). One underlying point and two different complex structures -/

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

variable {A : Atlas X} {B : Atlas Y} {C : Atlas Z} {F : X → Y} {G : Y → Z}
    {x : X} {f g : X → ℂ}
variable {U V W : Opens X} {S T : Set X}

namespace DoublePoint

variable {D E : Opens ℂ}

open Oka TrivSqZeroExt
open scoped DualNumber

theorem stalks_not_iso : ¬ Nonempty (stalk 0 ≃+* stalk 1) := by
  rintro ⟨e⟩
  exact not_reduced_stalk (isReduced_of_injective (e.symm.trans simple)
    (e.symm.trans simple).injective)

theorem spaces_not_iso : ¬ Nonempty ((power 0).object ≅ (power 1).object) := by
  rintro ⟨e⟩
  exact singular (simple_manifold.chart.ofIso e (origin 1))

theorem example_2_31_ii :
    IsComplexSpace (power 0).object ∧ IsComplexSpace (power 1).object ∧
    (power 0).support = ({0} : Set ℂ) ∧ (power 1).support = ({0} : Set ℂ) ∧
    Nonempty (stalk 0 ≃+* ℂ) ∧ Nonempty (stalk 1 ≃+* (Polynomial ℂ ⧸ squareIdeal)) ∧
    ¬ Nonempty (stalk 0 ≃+* stalk 1) ∧
    ¬ Nonempty ((power 0).object ≅ (power 1).object) ∧
    (∀ p : (power 0).base, ModeledAt (power 0).object p 0) ∧
    ¬ Reduced (power 1).object ∧ infinitesimal ≠ 0 ∧ infinitesimal ^ 2 = 0 ∧
    ∀ p : (⊤ : Opens (power 1).object.space), (power 1).object.value p infinitesimal = 0 :=
  ⟨complexSpace 0,complexSpace 1,support 0,support 1,⟨simple⟩,⟨polynomialStalk⟩,stalks_not_iso,
    spaces_not_iso,dimension_zero,not_reduced,infinitesimal_ne,infinitesimal_square,
    infinitesimal_value⟩

end DoublePoint

end Atlas

end ANNS.ChapterIII.ComplexGeometry
