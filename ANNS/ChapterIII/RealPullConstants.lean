module

public import ANNS.ChapterIII.RealPullDifferential
public import ANNS.ChapterII.CechBaseConstant

/-! # ANNS III.2.22. Pullback on the real resolution respects the inclusion of locally constant functions -/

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

open Comparison.BaseMap

def pullRealSheaf (k : ℕ) : P.realSheaf k ⟶ (push F).obj (Q.realSheaf k) :=
  ⟨{ app := fun U ↦ AddCommGrpCat.ofHom (P.pullReal Q hF U.unop k).toAddMonoidHom
     naturality := fun _ _ i ↦ ConcreteCategory.hom_ext _ _
       (fun v ↦ P.pullReal_res Q hF i.unop.le v) }⟩

theorem constant_at (c : RealSections U) (a : P.Display) (ha : x ∈ a.base) (hx : x ∈ U) :
    realAt (P.constantZero U c) a x = unitForm a.dim (c.val ⟨x,hx⟩ : ℂ) := by
  let v := P.constantZero U c
  have he := (P.constantZero_eq_real c (realValue_smooth v)).mp (realValue_zeroForm v).symm
  rw [he ⟨x,hx⟩]
  exact realAt_read_zero v a ha hx

theorem pullReal_constant :
    P.constants ≫ P.pullRealSheaf Q hF 0 =
      BaseMap.constant F ℝ ≫ (push F).map Q.constants := by
  ext U c
  change RealSections U.unop at c
  let g : RealSections (pre F U.unop) := BaseMap.sec F (BaseMap.constant F ℝ) U.unop c
  change P.pullReal Q hF U.unop 0 (P.constantZero U.unop c) = Q.constantZero (pre F U.unop) g
  apply real_ext
  intro a y ha hy
  obtain ⟨b,hb⟩ := P.displays_cover (F y)
  rw [P.pullReal_at Q hF _ a b ha hb hy,P.constant_at c b hb hy,
    Q.constant_at g a ha hy,unitForm_apply,unitForm_apply,map_smul,map_one]
  rfl


end Presentation

end HolBundle


end ANNS.ChapterIII.ComplexGeometry
