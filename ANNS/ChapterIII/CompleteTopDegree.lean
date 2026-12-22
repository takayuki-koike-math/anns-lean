module

public import ANNS.ChapterIII.SharpLineInverse
public import ANNS.ChapterIII.CompleteKahlerWeight

/-! # ANNS III.2.111. The complete case of the top-degree estimate with the exact gamma-sum -/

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
    [TopologicalSpace (TotalSpace (H 1) V)]

namespace Presentation

variable (P : Presentation A V 1)

open Bidegree Bidegree.WithFrame
open scoped TensorProduct

variable {U T R : Opens X} {p q : ℕ}

open Bidegree.WithFrame.Connection Bidegree.FiberHodge OneOne
open scoped ComplexOrder ComplexConjugate

variable {P} {b : A.Pure n} (g : Fundamental.Metric b)

namespace Hodge

open MeasureTheory HodgeVolume
open scoped InnerProductSpace

variable (h : P.Metric)
set_option backward.defeqAttrib.useBackward true

variable [MeasurableSpace X] [BorelSpace X] [SigmaCompactSpace X] [T2Space X]
open GraphCore L2Existence
open scoped LinearPMap

theorem inverseWeight_le (e : q ≤ n) (hq : 0 < q) (hp : h.IsPositive)
    (u : L2Forms g h n q) (x : X) :
    inverseWeight g h (top_positive g h e hq hp) u x ≤ weight g h (gammaSum g h e) u x := by
  rw [weight,← inv_mul_eq_div]
  exact (formula_184 g h e hq hp x (sectionOf g h u x)).2.2

theorem complete_2_111 (hc : g.Complete) (hg : g.Kahler) (hp : h.IsPositive)
    (e : q+1 ≤ n) {u : L2Forms g h n (q+1)}
    (hu : u ∈ (dolbeault g h n (q+1)).ker)
    (hi : Integrable (weight g h (gammaSum g h e) u) (dV g)) :
    ∃ f, (f,u) ∈ (dolbeault g h n q).graph ∧
      ‖f‖ ^ 2 ≤ ∫ x,weight g h (gammaSum g h e) u x ∂dV g :=
  remark_2_108 g h hc hg (gammaSum_positive g h ((positive_iff_displays h).mp hp)
    e (Nat.succ_pos _)) (top_bounds g h e) hu hi

end Hodge

end Presentation

end HolBundle

end ANNS.ChapterIII.ComplexGeometry
