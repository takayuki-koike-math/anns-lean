module

public import ANNS.ChapterIII.RealPullConstants
public import ANNS.ChapterIII.RealPullQuotient
public import ANNS.ChapterIII.DeRhamDimensionShift
public import ANNS.ChapterII.CechBaseDerived

/-! # ANNS III.2.22. Maps of the two short exact sequences of the real resolution -/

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

def pullCycleSheaf (k : ℕ) : P.cycleSheaf k ⟶ (push F).obj (Q.cycleSheaf k) :=
  ⟨{ app := fun U ↦ AddCommGrpCat.ofHom (P.pullCycle Q hF U.unop k).toAddMonoidHom
     naturality := fun _ _ i ↦ ConcreteCategory.hom_ext _ _
       (fun v ↦ Subtype.ext (P.pullReal_res Q hF i.unop.le v.val)) }⟩

theorem pullCycle_square (k : ℕ) :
    P.toClosed k ≫ P.pullCycleSheaf Q hF (k+1) =
      P.pullRealSheaf Q hF k ≫ (push F).map (Q.toClosed k) := by
  ext U v
  exact P.pullCycle_d Q hF (U := U.unop) (k := k) v

theorem pullCycle_first (v : P.ClosedReal ⊤ (k+1)) :
    pullSheaf F (P.pullCycleSheaf Q hF k) 1 (P.toFirst k v) =
      Q.toFirst k (P.pullCycle Q hF ⊤ (k+1) v) := by
  let w := (BaseMap.atTop (P.cycleSheaf (k+1))).symm v
  have he := pullSheaf_delta F (P.real_short k) (Q.real_short k)
    (P.pullCycleSheaf Q hF k) (P.pullRealSheaf Q hF k)
    (P.pullCycleSheaf Q hF (k+1)) rfl (P.pullCycle_square Q hF k) w
  refine he.trans ?_
  exact congrArg (connectingS (Q.real_short k) 0)
    (pullSheaf_section F (P.pullCycleSheaf Q hF (k+1)) v)

theorem pullCycle_zero (z : Hs (P.cycleSheaf 1) 1) :
    pullSheaf F (BaseMap.constant F ℝ) 2 (connectingS P.real_short_zero 1 z) =
      connectingS Q.real_short_zero 1 (pullSheaf F (P.pullCycleSheaf Q hF 1) 1 z) :=
  pullSheaf_delta F P.real_short_zero Q.real_short_zero
    (BaseMap.constant F ℝ) (P.pullRealSheaf Q hF 0) (P.pullCycleSheaf Q hF 1)
    (P.pullReal_constant Q hF) (P.pullCycle_square Q hF 0) z


end Presentation

end HolBundle


end ANNS.ChapterIII.ComplexGeometry
