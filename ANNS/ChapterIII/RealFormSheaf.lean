module

public import ANNS.ChapterIII.RealGluing
public import ANNS.ChapterII.TopologicalComparisonCochains

/-! # ANNS III.2.22. The sheaf of real k-forms in all coordinate displays -/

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

def realPresheaf (k : ℕ) : X.Presheaf AddCommGrpCat.{0} where
  obj W := AddCommGrpCat.of (P.RealForms W.unop k)
  map f := AddCommGrpCat.ofHom (P.realRes k f.unop.le).toAddMonoidHom
  map_id _ := ConcreteCategory.hom_ext _ _ (fun _ ↦ rfl)
  map_comp _ _ := ConcreteCategory.hom_ext _ _ (fun _ ↦ rfl)

theorem real_isSheaf (k : ℕ) : (P.realPresheaf k).IsSheaf := by
  apply (ANNS.ChapterII.definition_3_50_gluing _).mpr
  intro ι Q s hs
  change ∀ i, P.RealForms (Q i) k at s
  exact RealFamily.glue Q s hs

def realSheaf (k : ℕ) : AbSheaf X :=
  ⟨P.realPresheaf k,P.real_isSheaf k⟩

def sheafD (k : ℕ) : P.realSheaf k ⟶ P.realSheaf (k+1) :=
  ⟨{ app := fun U ↦ AddCommGrpCat.ofHom (P.realD U.unop k).toAddMonoidHom
     naturality := fun _ _ _ ↦ ConcreteCategory.hom_ext _ _ (fun _ ↦ rfl) }⟩

theorem sheafD_square (k : ℕ) : P.sheafD k ≫ P.sheafD (k+1) = 0 := by
  ext U v
  exact P.realD_square v

theorem real_ext_cover {ι : Type} (Q : ι → Opens X)
    {u v : P.RealForms (iSup Q) k}
    (he : ∀ i, P.realRes k (le_iSup Q i) u = P.realRes k (le_iSup Q i) v) : u = v := by
  apply real_ext
  intro a x hx ht
  obtain ⟨i,hi⟩ := Opens.mem_iSup.mp ht
  rw [← realAt_smaller u a (le_iSup Q i) hx hi,he i,realAt_smaller _ _ _ hx hi]


end Presentation

end HolBundle


end ANNS.ChapterIII.ComplexGeometry
