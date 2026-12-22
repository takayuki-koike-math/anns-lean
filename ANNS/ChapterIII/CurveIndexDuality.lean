module

public import ANNS.ChapterIII.CurveSerreDimensions

/-! # ANNS Exercise III.2 and (220). Serre duality for all Picard classes and the two-term index -/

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

open HolBundle HolBundle.Presentation HolBundle.Presentation.Hodge
open ANNS.NonnegativeCohomology
variable {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X]
    {A : ComplexGeometry.Atlas X} (b : A.Pure 1)

variable {M : Mod A.object} (m : Modules.Invertible M)
open FiberExpansion.Elliptic (twistRank)

include m in
theorem dual_dimension :
    Module.finrank ℂ (Serre.Group A M 1) =
      Module.finrank ℂ (Serre.Group A (Serre.twist b M) 0) := by
  let e := HolBundle.Gluing.sectionIso (A:=A) m
  obtain ⟨_,g⟩ := Serre.finite_pair b e 1 0
  let u := (Serre.induced e (Tangent.Hermitian.choose b) (q := 1) (l := 0) rfl).toLinearEquiv
  let v : StrongDual ℂ (Serre.Group A (Serre.twist b M) 0) ≃ₗ[ℂ]
      (Serre.Group A (Serre.twist b M) 0 →ₗ[ℂ] ℂ) :=
    LinearMap.toContinuousLinearMap.symm
  exact (u.trans v).finrank_eq.trans (by
    rw [Module.finrank_linearMap,Module.finrank_self,mul_one])

theorem dual_sections :
    Scalar.dim A.object.scalar ((first A.object).obj M) =
      hZero A.object (canonicalClass b - lineClass M m) := by
  rw [← twist_class b m,hZero_group,hOne_group,dual_dimension b m]

theorem index_rr (L : Picard.Classes A.object) :
    index A.object L =
      (hZero A.object L : ℤ) - hZero A.object (canonicalClass b - L) := by
  refine Quotient.inductionOn L ?_
  rintro ⟨N,n⟩
  exact congrArg (fun z : ℕ => (hZero A.object (lineClass N n) : ℤ) - z)
    (dual_sections b n)

theorem symmetry (L : Picard.Classes A.object) :
    index A.object (canonicalClass b - L) = -index A.object L := by
  rw [index_rr b,index_rr b L,sub_sub_cancel,neg_sub]

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.CurveIndex