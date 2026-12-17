module

public import ANNS.ChapterIII.FormScalarAction
public import ANNS.ChapterIII.TotalExterior
public import ANNS.ChapterIII.WedgeConjugation

/-! # ANNS III.2.21. Real differential forms in all displays, with scalar transition law -/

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

/-- A chart expression indexed by displays. The transition uses no bundle matrix. -/
abbrev Expressions (U : Opens X) := ∀ a : P.Inside U, Local a.val.domain

def Glues (w : P.Expressions U) : Prop :=
  ∀ (a b : P.Display) (ha : a.base ≤ U) (hb : b.base ≤ U) (e : a.base ≤ b.base),
    w ⟨a,ha⟩ = pull (a.substitution b e) (w ⟨b,hb⟩)

def RealForms (U : Opens X) (k : ℕ) : Submodule ℝ (P.Expressions U) where
  carrier := {w | P.Glues w ∧ ∀ a : P.Inside U,
    w a ∈ totalDegree a.val.domain k ∧ cbar a.val.domain (w a) = w a}
  zero_mem' := by
    refine ⟨fun _ _ _ _ _ ↦ (map_zero _).symm,fun a ↦ ⟨Submodule.zero_mem _,map_zero _⟩⟩
  add_mem' {u v} hu hv := by
    refine ⟨?_,fun a ↦ ⟨Submodule.add_mem _ (hu.2 a).1 (hv.2 a).1,?_⟩⟩
    · intro a b ha hb e
      rw [Pi.add_apply,Pi.add_apply,map_add,hu.1 a b ha hb e,hv.1 a b ha hb e]
    · rw [Pi.add_apply,map_add,(hu.2 a).2,(hv.2 a).2]
  smul_mem' l u hu := by
    refine ⟨?_,fun a ↦ ⟨?_,?_⟩⟩
    · intro a b ha hb e
      rw [Pi.smul_apply,Pi.smul_apply,← Complex.coe_smul,← Complex.coe_smul,
        map_smul,hu.1 a b ha hb e]
    · rw [Pi.smul_apply,← Complex.coe_smul]
      exact Submodule.smul_mem _ _ (hu.2 a).1
    · rw [Pi.smul_apply,← Complex.coe_smul,cbar_smul,Complex.conj_ofReal,(hu.2 a).2]

def asBase (u : P.RealForms U k) : P.BaseForm U := ⟨u.val,u.property.1⟩

end Presentation

end HolBundle


end ANNS.ChapterIII.ComplexGeometry
