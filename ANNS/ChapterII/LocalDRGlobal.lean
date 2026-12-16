module

public import ANNS.ChapterII.LocalDRDiagram
public import Mathlib.Algebra.Category.ModuleCat.ChangeOfRingsExact
public import ANNS.ChapterI.NonnegativeCohomologyHomology

/-! # ANNS II.3.65, II.3.73. Restriction of global scalars and genuinely supported sections. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite

namespace ANNS.ChapterII.LocalDeRham

open FunctionRegularity SheafModules
open scoped ContDiff Manifold
variable {X : TopCat.{0}} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [ChartedSpace E X] {U V W : Opens X} {P Q : LinearOpenPresheaf.{0,0} X}

attribute [local instance] ANNS.ChapterII.sections_additive

abbrev RingOf (X : TopCat.{0}) := (Coeff X).obj.obj (op ⊤)

def scalars (X : TopCat.{0}) : ℂ →+* RingOf X where
  toFun z := (localValues X ⊤).sectionOf (fun _ ↦ z)
    (fun _ ↦ ⟨trivial,Filter.Eventually.of_forall fun _ ↦ rfl⟩)
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl

abbrev toComplex (X : TopCat.{0}) := ModuleCat.restrictScalars.{0} (scalars X)
abbrev Γ (X : TopCat.{0}) := SheafOfModules.evaluation.{0} (Coeff X) (op ⊤)
abbrev Γc (X : TopCat.{0}) [T2Space X] := gamma (Coeff X) (Supports.compact X)

abbrev H (X : TopCat.{0}) (q : ℕ) :=
  sheafCohomology X (Coeff X) ⊤ q ⋙ toComplex X
abbrev Hc (X : TopCat.{0}) [T2Space X] (q : ℕ) :=
  compactCohomology (Coeff X) q ⋙ toComplex X
variable [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ,E) ∞ X] [T2Space X] [SigmaCompactSpace X]

namespace Weights

variable (w : Weights E P)

theorem scalar_smul (z : ℂ) (s : P.obj ⊤) :
    ((scalars X z) • (show Sec (Coeff X) w.term ⊤ from s) : P.obj ⊤) = z • s :=
  w.scale_const ⊤ ((localToSmooth 𝓘(ℝ,E) X ⊤).hom.app (op ⊤) (scalars X z)) z
    (fun _ ↦ rfl) s

def globalEquiv :
    (toComplex X).obj ((Γ X).obj w.term) ≃ₗ[ℂ] P.obj ⊤ where
  toFun s := s
  invFun s := s
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' z s := w.scalar_smul z s

def compact : Submodule ℂ (P.obj ⊤) where
  carrier := {s | IsCompact (supp (Coeff X) (F := w.term) s)}
  zero_mem' := (supported (Coeff X) (Supports.compact X) w.term).zero_mem
  add_mem' := (supported (Coeff X) (Supports.compact X) w.term).add_mem
  smul_mem' z s h := by
    change IsCompact (supp (Coeff X) (F := w.term) (z • s))
    rw [← w.scalar_smul]
    exact (supported (Coeff X) (Supports.compact X) w.term).smul_mem (scalars X z) h

def compactEquiv :
    (toComplex X).obj ((Γc X).obj w.term) ≃ₗ[ℂ] w.compact where
  toFun s := s
  invFun s := s
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' z s := Subtype.ext (w.scalar_smul z
    (show supported (Coeff X) (Supports.compact X) w.term from s).val)

end Weights

end ANNS.ChapterII.LocalDeRham
