module

public import ANNS.ChapterIII.FlatDoubleLemma
public import ANNS.ChapterIII.UnitaryHodgeSymmetry

/-! # ANNS III.2.126. The type filtration of the genuine total complex -/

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

def step (P : Presentation A V r) (k l : ℕ) : Submodule ℂ (P.MixedForm ⊤) :=
  Submodule.span ℂ {v | ∃ p q : ℕ, p+q=k ∧ l ≤ p ∧ P.ofDegree p q v.val}

theorem step_mem {v : P.MixedForm ⊤} (hv : P.ofDegree p q v.val)
    (e : p+q = k) (hl : l ≤ p) : v ∈ step P k l :=
  Submodule.subset_span ⟨p,q,e,hl,hv⟩

theorem total_of_type {v : P.MixedForm ⊤} (hv : P.ofDegree p q v.val)
    (e : p+q = k) : v ∈ totalFormsE P ⊤ k :=
  fun c i ↦ total_mem (hv c.val c.property i) e

theorem step_le : step P k l ≤ totalFormsE P ⊤ k := by
  apply Submodule.span_le.mpr
  rintro v ⟨_,_,e,_,hv⟩
  exact total_of_type hv e


theorem assemble_sum (v : Pieces P ⊤ k) :
    assemble P ⊤ k v = ∑ i, P.asMixed ⊤ i.val (k-i.val) (v i) := rfl

theorem assemble_step (v : Pieces P ⊤ k) : assemble P ⊤ k v ∈ step P k 0 := by
  rw [assemble_sum]
  apply Submodule.sum_mem
  intro i _
  exact step_mem (p := i.val) (q := k-i.val)
    (v := P.asMixed ⊤ i.val (k-i.val) (v i)) (v i).property.2
    (Nat.add_sub_of_le (by omega)) (Nat.zero_le _)

theorem step_zero : step P k 0 = totalFormsE P ⊤ k := by
  apply le_antisymm (step_le (P := P))
  intro v hv
  have he := assemble_step (totalComponents hv)
  rwa [assemble_decompose] at he

theorem step_end (hl : k < l) : step P k l = ⊥ := by
  apply eq_bot_iff.mpr
  apply Submodule.span_le.mpr
  rintro v ⟨p,q,e,ha,_⟩
  omega

theorem step_differential {v : P.MixedForm ⊤} (hv : v ∈ step P k l) :
    h.connection.D ⊤ v ∈ step P (k+1) l := by
  induction hv using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨p,q,e,hl,ht⟩ := hy
    rw [mixed_decomposition,LinearMap.add_apply]
    exact Submodule.add_mem _ (step_mem (hol_type h ht) (by omega) (by omega))
      (step_mem (anti_type ht) (by omega) hl)
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add _ _ _ _ a d => rw [map_add]; exact Submodule.add_mem _ a d
  | smul c _ _ a => rw [map_smul]; exact Submodule.smul_mem _ c a

theorem total_differential {v : P.MixedForm ⊤} (hv : v ∈ totalFormsE P ⊤ k) :
    h.connection.D ⊤ v ∈ totalFormsE P ⊤ (k+1) :=
  step_le (l := 0) (step_differential h (v := v) (k := k) (l := 0) (by rwa [step_zero]))

end DeRham

end Hodge

end Presentation

end HolBundle

end ANNS.ChapterIII.ComplexGeometry
