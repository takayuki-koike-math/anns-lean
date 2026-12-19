module

public import ANNS.ChapterIII.FormalEnergy
public import ANNS.ChapterIII.NakanoIdentity

/-! # ANNS III.2.106. The exact energy identity and its lower bound (178) -/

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

namespace HolBundle

open Atlas Function Matrix Bundle GeometricDescent
open scoped CousinData.Vector Bundle

variable {A : Atlas X} {x : X} {r s t : ℕ}

variable {V : X → Type} [∀ x, AddCommGroup (V x)] [∀ x, Module ℂ (V x)]
    [TopologicalSpace (TotalSpace (H r) V)]

namespace Presentation

variable (P : Presentation A V r)

open Bidegree Bidegree.WithFrame
open scoped TensorProduct

variable {U T R : Opens X} {p q : ℕ}

open Bidegree.WithFrame.Connection Bidegree.FiberHodge OneOne
open scoped ComplexOrder ComplexConjugate

variable {P} {b : A.Pure n} (g : Fundamental.Metric b)

namespace Hodge

variable (P) (U : Opens X)

variable {P U}
open MeasureTheory HodgeVolume
variable {K : Set X}

variable (h : P.Metric)

open NormalCoordinates

variable [MeasurableSpace X] [BorelSpace X] [SigmaCompactSpace X] [T2Space X]

/-- Exact energy balance; keeping the imaginary part proves that the
integrated curvature term is real on the diagonal. -/
theorem energy_identity (hg : g.Kahler) {u : P.MixedForm ⊤} (hu : Compact u) :
    ((l2Norm g h (anti P ⊤ u) ^ 2 + l2Norm g h (antiDag g h ⊤ u) ^ 2 : ℝ) : ℂ) =
      ((l2Norm g h (hol h ⊤ u) ^ 2 + l2Norm g h (holDag g P ⊤ u) ^ 2 : ℝ) : ℂ)
        + ∫ x,point g h (nakano g h ⊤ u) u x ∂dV g := by
  rw [← box_energy g h hu,← boxPrime_energy g h hu,formula_177 g h hg,
    LinearMap.add_apply,l2_add _ _ _ _ hu]
  rfl

/-- ANNS (178), in the real order on ℂ. -/
theorem formula_178 (hg : g.Kahler) {u : P.MixedForm ⊤} (hu : Compact u) :
    (∫ x,point g h (nakano g h ⊤ u) u x ∂dV g) ≤
      ((l2Norm g h (anti P ⊤ u) ^ 2 + l2Norm g h (antiDag g h ⊤ u) ^ 2 : ℝ) : ℂ) := by
  rw [energy_identity g h hg hu]
  exact le_add_of_nonneg_left (Complex.nonneg_iff.mpr
    ⟨add_nonneg (sq_nonneg _) (sq_nonneg _),rfl⟩)

theorem estimate_real (hg : g.Kahler) {u : P.MixedForm ⊤} (hu : Compact u) :
    (∫ x,(point g h (nakano g h ⊤ u) u x).re ∂dV g) ≤
      l2Norm g h (anti P ⊤ u) ^ 2 + l2Norm g h (antiDag g h ⊤ u) ^ 2 := by
  have hi : Integrable (point g h (nakano g h ⊤ u) u) (dV g) :=
    point_integrable g h (Or.inr hu)
  exact (integral_re hi).trans_le (Complex.le_def.mp (formula_178 g h hg hu)).1

end Hodge

end Presentation

end HolBundle

end ANNS.ChapterIII.ComplexGeometry
