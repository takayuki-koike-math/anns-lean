module

public import ANNS.ChapterIII.ParallelScalarFunctions
public import ANNS.ChapterII.LocalDRFrameIso

/-! # ANNS III.2.126. The constant unit gives a global frame of the scalar de Rham complex -/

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


local notation "P₁" => ProductBundle.bundle A 1
local notation "u₁" => IsUnitaryFlat.trivial A 1

def oneOn (A : Atlas X) (U : Opens X) : (ProductBundle.bundle A 1).Form U 0 0 :=
  let P := ProductBundle.bundle A 1
  P.functionEncoding.toForm U (P.resHol le_top (scalarOne A))

theorem represents_one (A : Atlas X) (U : Opens X) :
    (ProductBundle.bundle A 1).Represents (fun _ : U ↦ (1 : H 1)) (oneOn A U) :=
  fun a _ h hU i ↦ (ProductBundle.bundle A 1).functionEncoding.toForm_apply _ a h hU i

theorem oneOn_ne_zero (A : Atlas X) (hx : (U : Set X).Nonempty) : oneOn A U ≠ 0 := by
  obtain ⟨x,hx⟩ := hx
  intro e
  let P := ProductBundle.bundle A 1
  have z : P.resHol (le_top : U ≤ ⊤) (scalarOne A) = 0 :=
    P.functionEncoding.toForm_injective U (e.trans (map_zero _).symm)
  exact one_ne_zero (α := ℂ) (congrArg (fun v : P.HolSections U ↦ v.val ⟨x,hx⟩ 0) z)

def scalarFrame :
    letI := b.charted
    (diagram u₁ b).Frame := by
  letI := b.charted
  let s (U : Opens X) := (zeroPieces P₁ U).symm (oneOn A U)
  refine ⟨fun U ↦ ⟨s U,?_⟩,?_,?_⟩
  · apply assemble_injective (P := P₁) (k := 1) (U := U)
    change assemble P₁ U 1 (differential (u₁).metric U 0 (s U)) = assemble P₁ U 1 0
    rw [assemble_d,map_zero,zero_assemble,show zeroPieces P₁ U (s U) = _ from
      (zeroPieces P₁ U).apply_symm_apply _]
    exact closed_of_parallel g u₁ (represents_one A U) (constant_parallel A U)
  · intro V U i
    change (presheaf P₁ 0).restriction V U i (s U) = s V
    apply (zeroPieces P₁ V).injective
    change (P₁).restrictForm 0 0 i (zeroPieces P₁ U (s U)) = zeroPieces P₁ V (s V)
    simp only [s,Equiv.apply_symm_apply,oneOn,← Encoding.natural]
    rfl
  · intro U hx h
    apply oneOn_ne_zero A hx
    exact ((zeroPieces P₁ U).apply_symm_apply _).symm.trans
      (congrArg (zeroPieces P₁ U) (show s U = 0 from h))

end DeRham

end Hodge

end Presentation

end HolBundle

end ANNS.ChapterIII.ComplexGeometry
