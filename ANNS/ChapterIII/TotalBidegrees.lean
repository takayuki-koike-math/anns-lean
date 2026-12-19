module

public import ANNS.ChapterIII.BidegreeColumns

/-! # ANNS III.2.124. Total smooth forms as a finite direct sum in the bundle, in all degrees -/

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


def totalFormsE (P : Presentation A V r) (U : Opens X) (k : ℕ) :
    Submodule ℂ (P.MixedForm U) where
  carrier := {v | ∀ a i, v.val a i ∈ totalDegree a.val.domain k}
  zero_mem' _ _ := Submodule.zero_mem _
  add_mem' hv hw a i := Submodule.add_mem _ (hv a i) (hw a i)
  smul_mem' c _ hv a i := Submodule.smul_mem _ c (hv a i)

abbrev Pieces (P : Presentation A V r) (U : Opens X) (k : ℕ) :=
  ∀ i : Fin (k+1), P.Form U i.val (k-i.val)

def assemble (P : Presentation A V r) (U : Opens X) (k : ℕ) :
    Pieces P U k →ₗ[ℂ] P.MixedForm U where
  toFun v := ∑ i, P.asMixed U i.val (k-i.val) (v i)
  map_add' _ _ := by simp only [Pi.add_apply,map_add,Finset.sum_add_distrib]
  map_smul' _ _ := by simp only [RingHom.id_apply,Pi.smul_apply,map_smul,Finset.smul_sum]

theorem assemble_at (v : Pieces P U k) (a : P.Inside U) :
    (assemble P U k v).val a = ∑ i, (v i).val a := by
  let e := (LinearMap.proj a : P.Columns U →ₗ[ℂ] _) ∘ₗ (P.mixed U).subtype
  exact map_sum e (fun i : Fin (k+1) ↦ P.asMixed U i.val (k-i.val) (v i)) Finset.univ

theorem assemble_mem (v : Pieces P U k) : assemble P U k v ∈ totalFormsE P U k := by
  intro a j
  rw [assemble_at,Finset.sum_apply]
  exact Submodule.sum_mem _ fun i _ ↦ total_mem ((v i).property.2 a.val a.property j)
    (Nat.add_sub_of_le (by omega))

theorem assemble_part (v : Pieces P U k) (a : P.Inside U) (i : Fin (k+1)) :
    typeColumn i.val (k-i.val) ((assemble P U k v).val a) = (v i).val a := by
  rw [assemble_at]
  exact part_of_sum (v := fun j ↦ (v j).val a) (fun j ↦ (v j).property.2 a.val a.property) i

theorem assemble_injective : Function.Injective (assemble P U k) := by
  intro v w e
  funext i
  apply Subtype.ext
  funext a
  rw [← assemble_part v a i,← assemble_part w a i,e]

def totalComponents {v : P.MixedForm U} (hv : v ∈ totalFormsE P U k) : Pieces P U k :=
  fun i ↦ ⟨fun a ↦ typeColumn i.val (k-i.val) (v.val a),by
    intro a c ha hc e
    dsimp only
    rw [P.mixed_change v a c ha hc e]
    exact transform_part a c e (hv ⟨c,hc⟩) i,fun _ _ ↦ part_type _ _ _⟩

theorem assemble_decompose {v : P.MixedForm U} (hv : v ∈ totalFormsE P U k) :
    assemble P U k (totalComponents hv) = v := by
  apply Subtype.ext
  funext a
  rw [assemble_at]
  exact parts_sum (hv a)

def sumEquiv (P : Presentation A V r) (U : Opens X) (k : ℕ) :
    Pieces P U k ≃ₗ[ℂ] totalFormsE P U k :=
  LinearEquiv.ofBijective ((assemble P U k).codRestrict _ assemble_mem)
    ⟨fun _ _ e ↦ assemble_injective (congrArg Subtype.val e),
      fun v ↦ ⟨totalComponents v.property,Subtype.ext (assemble_decompose v.property)⟩⟩

end Hodge

end Presentation

end HolBundle

end ANNS.ChapterIII.ComplexGeometry
