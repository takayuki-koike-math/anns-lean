module

public import ANNS.ChapterIII.RealFormSheaf

/-! # ANNS III.2.22. Sheaves of closed forms, with their sectionwise kernels -/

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

def cyclePresheaf (k : ℕ) : X.Presheaf AddCommGrpCat.{0} where
  obj U := AddCommGrpCat.of (P.ClosedReal U.unop k)
  map f := AddCommGrpCat.ofHom (P.closedRes k f.unop.le).toAddMonoidHom
  map_id _ := ConcreteCategory.hom_ext _ _ (fun _ ↦ rfl)
  map_comp _ _ := ConcreteCategory.hom_ext _ _ (fun _ ↦ rfl)

theorem cycle_isSheaf (k : ℕ) : (P.cyclePresheaf k).IsSheaf := by
  apply (ANNS.ChapterII.definition_3_50_gluing _).mpr
  intro ι Q s hs
  change ∀ i, P.ClosedReal (Q i) k at s
  have hg : RealFamily.Agrees Q (fun i ↦ (s i).val) :=
    fun i j ↦ congrArg Subtype.val (show
      P.closedRes k (inf_le_left (b := Q j)) (s i) =
      P.closedRes k (inf_le_right (a := Q i)) (s j) from hs i j)
  obtain ⟨u,hu,he⟩ := RealFamily.glue Q (fun i ↦ (s i).val) hg
  have h : P.realD (iSup Q) k u = 0 := by
    apply P.real_ext_cover Q
    intro i
    rw [P.realRes_d,hu i,map_zero]
    exact (s i).property
  refine ⟨⟨u,h⟩,fun i ↦ Subtype.ext (hu i),?_⟩
  intro w hw
  change P.ClosedReal (iSup Q) k at w
  refine Subtype.ext (he w.val (fun i ↦ ?_))
  exact congrArg Subtype.val (show P.closedRes k (le_iSup Q i) w = s i from hw i)

def cycleSheaf (k : ℕ) : AbSheaf X := ⟨P.cyclePresheaf k,P.cycle_isSheaf k⟩

def includeClosed (k : ℕ) : P.cycleSheaf k ⟶ P.realSheaf k :=
  ⟨{ app := fun U ↦ AddCommGrpCat.ofHom (P.ClosedReal U.unop k).subtype.toAddMonoidHom
     naturality := fun _ _ _ ↦ ConcreteCategory.hom_ext _ _ (fun _ ↦ rfl) }⟩

def toClosed (k : ℕ) : P.realSheaf k ⟶ P.cycleSheaf (k+1) :=
  ⟨{ app := fun U ↦ AddCommGrpCat.ofHom (P.closedD U.unop k).toAddMonoidHom
     naturality := fun _ _ _ ↦ ConcreteCategory.hom_ext _ _ (fun _ ↦ rfl) }⟩

def differentialSequence (k : ℕ) : ShortComplex (AbSheaf X) :=
  ShortComplex.mk (P.includeClosed k) (P.toClosed k) (by
    ext U v
    change P.ClosedReal U.unop k at v
    exact Subtype.ext v.property)


end Presentation

end HolBundle


end ANNS.ChapterIII.ComplexGeometry
