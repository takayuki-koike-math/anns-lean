module

public import ANNS.ChapterIII.CurveIndexFormula
public import ANNS.ChapterIII.FiberSerreTwist

/-! # ANNS Exercise III.2 and (220). Dimensions of sections and the class of the Serre dual -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 220000

open Set Filter Function
open scoped Topology Classical
namespace ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.CurveIndex

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open AlgebraicGeometry ANNS.ChapterII ANNS.ChapterII.Ringed ComplexTangent
open ANNS.ChapterII.SheafModules
open OrderedCech OrderedCech.Comparison
attribute [local instance] OrderedCech.has_ext
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 5400
open Descent
variable {R : LocRingSpC}

def hZero (R : LocRingSpC) : Picard.Classes R → ℕ :=
  Quotient.lift (s:=lineRelation R.space.toRingedSpace)
    (fun L => Scalar.dim R.scalar ((sections R).obj L.val))
    (fun _ _ ⟨e⟩ => Scalar.dim_eq R.scalar ((sections R).mapIso e))

theorem hZero_line {M : Mod R} (m : Modules.Invertible M) :
    hZero R (lineClass M m) = Scalar.dim R.scalar ((sections R).obj M) := rfl

open HolBundle HolBundle.Presentation HolBundle.Presentation.Hodge
open ANNS.NonnegativeCohomology
variable {X : Type} [TopologicalSpace X] 
    {A : ComplexGeometry.Atlas X} (b : A.Pure 1)

def canonicalClass : Picard.Classes A.object := Line.cl (Tangent.canonical b)

variable {M : Mod A.object} (m : Modules.Invertible M)
open FiberExpansion.Elliptic (canonicalRank twistRank)

theorem twist_class :
    lineClass (Serre.twist b M) (twistRank (X:=TopCat.of X) b m) =
      canonicalClass b - lineClass M m := by
  have a : lineClass (Tangent.omega b 1) (canonicalRank (X:=TopCat.of X) b) = canonicalClass b :=
    (class_eq_iff _ (Tangent.canonical b).rank).mpr ⟨(Tangent.canonicalIso b).symm⟩
  exact (Framing.remark_3_104_tensor (canonicalRank (X:=TopCat.of X) b)
    (RankDescent.dual_rank m)).trans (by rw [a,RankDescent.dual_class,sub_eq_add_neg])

theorem hZero_group :
    hZero A.object (lineClass M m) = Module.finrank ℂ (Serre.Group A M 0) :=
  (Scalar.dim_eq A.object.scalar ((sheafCohomology_zero A.object.space.toTopCat _ ⊤).app M)).symm

theorem hOne_group : Scalar.dim A.object.scalar ((first A.object).obj M) =
    Module.finrank ℂ (Serre.Group A M 1) := rfl

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.CurveIndex