module

public import ANNS.ChapterIII.TotalComplexPresheaf

/-! # ANNS III.2.126. The flat total differential as a morphism of sheaves -/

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


namespace DeRham
variable {l a d : ℕ}
set_option synthInstance.maxHeartbeats 240000

open ANNS.ChapterII.LocalDeRham ANNS.ChapterII.SheafModules
open ANNS (LinearOpenPresheaf)
open Dolbeault
set_option maxHeartbeats 1300000


theorem open_sum (v : Pieces P U k) :
    assemble P U k v = ∑ i, P.asMixed U i.val (k-i.val) (v i) := rfl

theorem d_member (v : Pieces P U k) :
    h.connection.D U (assemble P U k v) ∈ totalFormsE P U (k+1) := by
  rw [open_sum,map_sum]
  apply Submodule.sum_mem
  intro i _
  rw [mixed_decomposition,LinearMap.add_apply]
  have ht : P.ofDegree i.val (k-i.val) (P.asMixed U i.val (k-i.val) (v i)).val :=
    (v i).property.2
  exact Submodule.add_mem _
    (fun a j ↦ total_mem (hol_type h ht a.val a.property j) (by omega))
    (fun a j ↦ total_mem (anti_type ht a.val a.property j) (by omega))

def differential (U : Opens X) (k : ℕ) : Pieces P U k →ₗ[ℂ] Pieces P U (k+1) :=
  (sumEquiv P U (k+1)).symm.toLinearMap.comp
    (((h.connection.D U).comp (assemble P U k)).codRestrict _ (d_member h))

theorem assemble_d (v : Pieces P U k) :
    assemble P U (k+1) (differential h U k v) =
      h.connection.D U (assemble P U k v) :=
  congrArg Subtype.val ((sumEquiv P U (k+1)).apply_symm_apply ⟨_,d_member h v⟩)

theorem assemble_restrict (i : T ≤ U) (v : Pieces P U k) :
    assemble P T k ((presheaf P k).restriction T U i v) =
      P.restrictMixed i (assemble P U k v) := by
  rw [open_sum,open_sum,map_sum]
  rfl

theorem differential_square (v : Pieces P U k) :
    differential u.metric U (k+1) (differential u.metric U k v) = 0 := by
  apply assemble_injective
  rw [assemble_d,assemble_d,u.d_square,map_zero]

def differentialMap (k : ℕ) :
    LinearOpenPresheaf.Hom (presheaf P k) (presheaf P (k+1)) where
  component U := differential h U k
  natural U T i v := by
    apply assemble_injective (P := P) (U := U) (k := k+1)
    exact (assemble_d h ((presheaf P k).restriction U T i v)).trans
      ((congrArg (h.connection.D U) (assemble_restrict i (v : Pieces P T k))).trans
        ((assemble_restrict i (differential h T k v)).trans
          (congrArg (P.restrictMixed i) (assemble_d h (v : Pieces P T k)))).symm)

def diagram (b : A.Pure n) :
    letI := b.charted
    LocalDeRham.Diagram (H n) (TopCat.of X) := by
  letI := b.charted
  exact ⟨presheaf P,weight P b,differentialMap u.metric,fun _ _ v ↦ differential_square u v⟩

end DeRham

end Hodge

end Presentation

end HolBundle

end ANNS.ChapterIII.ComplexGeometry
