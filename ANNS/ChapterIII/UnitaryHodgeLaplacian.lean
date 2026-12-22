module

public import ANNS.ChapterIII.UnitaryKahlerBrackets
public import ANNS.ChapterIII.SmoothL2Definite
public import ANNS.ChapterIII.FormalEnergy

/-! # ANNS III.2.124. The Hodge Laplacian of the flat connection and formula (188) -/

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

open Bidegree.WithFrame.Connection

open AnalyticGeometry AnalyticGeometry.SpaceBundle
open scoped ComplexOrder ComplexConjugate Matrix
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 6800
set_option maxHeartbeats 2080000

namespace Hodge
open MeasureTheory HodgeVolume
variable {P} {b : A.Pure n} (g : Fundamental.Metric b) (h : P.Metric)
    (u : P.IsUnitaryFlat)

def totalDag (U : Opens X) : Module.End ℂ (P.MixedForm U) :=
  holDag g P U + antiDag g h U

def totalLaplace (U : Opens X) : Module.End ℂ (P.MixedForm U) :=
  h.connection.D U * totalDag g h U + totalDag g h U * h.connection.D U

theorem laplace_sum (hg : g.Kahler) (U : Opens X) :
    totalLaplace g h U = box g h U + boxPrime g h U := by
  have hh := hol_antiDag g h hg U
  have ha := anti_holDag g h hg U
  rw [totalLaplace, totalDag, mixed_decomposition, box, boxPrime]
  simp only [add_mul, mul_add]
  calc
    _ = (anti P U * antiDag g h U + antiDag g h U * anti P U) +
        (hol h U * holDag g P U + holDag g P U * hol h U) +
        (hol h U * antiDag g h U + antiDag g h U * hol h U) +
        (anti P U * holDag g P U + holDag g P U * anti P U) := by abel
    _ = _ := by rw [hh,ha,add_zero,add_zero]

theorem formula_188 (hg : g.Kahler) (U : Opens X) :
    totalLaplace g u.metric U = (2 : ℂ) • box g u.metric U ∧
    totalLaplace g u.metric U = (2 : ℂ) • boxPrime g u.metric U := by
  rw [laplace_sum g u.metric hg U, flat_boxes g u hg U,two_smul ℂ]
  exact ⟨rfl,rfl⟩

theorem compact_global [CompactSpace X] (v : P.MixedForm ⊤) : Compact v :=
  ⟨univ,isCompact_univ,fun _ _ hx ↦ (hx trivial).elim⟩

variable [MeasurableSpace X] [BorelSpace X] [T2Space X] [CompactSpace X]

theorem total_formal : Formal g h (h.connection.D ⊤) (totalDag g h ⊤) := by
  intro v w _
  rw [mixed_decomposition,totalDag,LinearMap.add_apply,LinearMap.add_apply,
    l2_add g h _ _ (compact_global w),l2_add_right g h (compact_global v),
    hol_formal g h v w (Or.inl (compact_global v)), anti_formal g h v w (Or.inl (compact_global v))]

end Hodge

end Presentation

end HolBundle

end ANNS.ChapterIII.ComplexGeometry
