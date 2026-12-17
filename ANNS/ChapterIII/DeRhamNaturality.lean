module

public import ANNS.ChapterIII.RealPullSequence
public import ANNS.ChapterII.CechBaseSingular

/-! # ANNS III.2.22. Comparison with the derived pullback of the real constant sheaf -/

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

variable {X Y : TopCat.{0}}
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

open OrderedCech OrderedCech.Comparison OrderedCech.TopologicalComparison
attribute [local instance] OrderedCech.has_ext

variable {B : Atlas Y} {W : Y → Type} [∀ y, AddCommGroup (W y)] [∀ y, Module ℂ (W y)]
    [TopologicalSpace (TotalSpace (H s) W)] (Q : Presentation B W s)
    {F : Y ⟶ X} (hF : B.Regular A F) {y : Y}

open Comparison.BaseMap RealComparison

variable [T2Space X] [ParacompactSpace X] [T2Space Y] [ParacompactSpace Y]

theorem deRhamTwo_natural (z : P.DR ⊤ 2) :
    Q.deRhamTwo (P.pullDR Q hF ⊤ 2 z) = pullConstant F ℝ 2 (P.deRhamTwo z) := by
  obtain ⟨v,rfl⟩ := P.dr_surj ⊤ 2 z
  rw [P.deRhamTwo_apply,map_neg]
  exact congrArg Neg.neg ((P.pullCycle_zero Q hF (P.toFirst 1 v)).trans
    (congrArg (connectingS Q.real_short_zero 1) (P.pullCycle_first Q hF v))).symm


end Presentation

end HolBundle


end ANNS.ChapterIII.ComplexGeometry
