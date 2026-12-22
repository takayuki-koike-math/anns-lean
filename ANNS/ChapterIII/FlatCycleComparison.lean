module

public import ANNS.ChapterIII.FlatDeRhamGroup
public import ANNS.ChapterIII.TotalComplexDifferential

/-! # ANNS III.2.126. Global cycles of the sheaf resolution and the total complex -/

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


abbrev closedPieces (k : ℕ) :=
  ANNS.NonnegativeCohomology.cycles (differential u.metric ⊤) k

abbrev exactPieces (k : ℕ) :=
  ANNS.NonnegativeCohomology.boundaries (differential u.metric ⊤)
    (fun _ v ↦ differential_square u v) k

abbrev pieceCohomology (k : ℕ) :=
  ANNS.NonnegativeCohomology.Cohomology (differential u.metric ⊤)
    (fun _ v ↦ differential_square u v) k

theorem closes (v : Pieces P ⊤ k) :
    v ∈ closedPieces u k ↔ u.metric.connection.D ⊤ (assemble P ⊤ k v) = 0 := by
  change differential u.metric ⊤ k v = 0 ↔ _
  rw [← assemble_d,← map_zero (assemble P ⊤ (k+1)),assemble_injective.eq_iff]

def sumClosed (k : ℕ) : closedPieces u k →ₗ[ℂ] cycles u k :=
  ((assemble P ⊤ k).comp (closedPieces u k).subtype).codRestrict _
    (fun v ↦ ⟨assemble_mem v.val,(closes u v.val).mp v.property⟩)

def cycleEquiv (k : ℕ) : closedPieces u k ≃ₗ[ℂ] cycles u k :=
  LinearEquiv.ofBijective (sumClosed u k) (by
    constructor
    · exact fun _ _ e ↦ Subtype.ext (assemble_injective (congrArg Subtype.val e))
    · intro v
      have ht := v.property.1
      have hc : u.metric.connection.D ⊤ v.val = 0 := v.property.2
      have h : totalComponents ht ∈ closedPieces u k :=
        (closes u _).mpr (by rw [assemble_decompose]; exact hc)
      exact ⟨⟨_,h⟩,Subtype.ext (assemble_decompose ht)⟩)

theorem cycleEquiv_apply (v : closedPieces u k) :
    (cycleEquiv u k v).val = assemble P ⊤ k v.val := rfl

theorem mapped_boundaries (k : ℕ) :
    (exactPieces u k).map (cycleEquiv u k).toLinearMap = relations u k := by
  cases k with
  | zero =>
    change Submodule.map _ ⊥ = _
    rw [Submodule.map_bot]
    apply le_antisymm bot_le
    intro v hv
    obtain ⟨w,hw,he⟩ := (show v.val ∈ boundaries u 0 from hv)
    have e : w = 0 := (Submodule.mem_bot ℂ).mp hw
    rw [e,map_zero] at he
    exact (Submodule.mem_bot ℂ).mpr (Subtype.ext he.symm)
  | succ k =>
    apply le_antisymm
    · rintro _ ⟨_,⟨v,rfl⟩,rfl⟩
      exact ⟨assemble P ⊤ k v,assemble_mem v,(assemble_d u.metric v).symm⟩
    · intro v hv
      obtain ⟨w,hw,he⟩ := (show v.val ∈ boundaries u (k+1) from hv)
      change w ∈ totalFormsE P ⊤ k at hw
      refine ⟨_,⟨totalComponents hw,rfl⟩,Subtype.ext ?_⟩
      change assemble P ⊤ _ (differential u.metric ⊤ k (totalComponents hw)) = _
      rw [assemble_d,assemble_decompose,he]

def groupEquiv (k : ℕ) : pieceCohomology u k ≃ₗ[ℂ] Group u k :=
  Submodule.Quotient.equiv (exactPieces u k) (relations u k)
    (cycleEquiv u k) (mapped_boundaries u k)

end DeRham

end Hodge

end Presentation

end HolBundle

end ANNS.ChapterIII.ComplexGeometry
