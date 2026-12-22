module

public import ANNS.ChapterIII.CurrentScaleTransition

/-! # ANNS III.2.114. The ring identities for smooth multiplication on distribution columns -/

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


open LocalDolbeault
variable {P}
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 4096

open Plurisubharmonic.PotentialCurrent AnalyticGeometry.Integration.Restriction

namespace Display

variable (a b c : P.Display)

variable {f g k : X → ℂ}
open Bidegree.Frame

theorem current_scale_eq (hf : P.SmoothOn ⊤ f) (hg : P.SmoothOn ⊤ g)
    (he : EqOn f g a.base) (S : Field (Current a.domain) a.dim) :
    currentField (a.scalarOn hf) S = currentField (a.scalarOn hg) S := by
  apply a.scaled_ext
  intro η
  rw [action_currentField,action_currentField]
  apply congrArg
  apply a.test_ext
  intro x hx
  rw [a.ev_scaled hf hx,a.ev_scaled hg hx,he hx]

theorem current_scale_add (hf : P.SmoothOn ⊤ f) (hg : P.SmoothOn ⊤ g) (hk : P.SmoothOn ⊤ k)
    (he : ∀ x,k x = f x + g x) (S : Field (Current a.domain) a.dim) :
    currentField (a.scalarOn hk) S = currentField (a.scalarOn hf) S + currentField (a.scalarOn hg) S := by
  apply a.scaled_ext
  intro η
  rw [map_add,LinearMap.add_apply,action_currentField,action_currentField,action_currentField,
    ← map_add]
  apply congrArg
  apply a.test_ext
  intro x hx
  rw [map_add,a.ev_scaled hk hx,a.ev_scaled hf hx,a.ev_scaled hg hx,he,add_smul]

theorem current_scale_mul (hf : P.SmoothOn ⊤ f) (hg : P.SmoothOn ⊤ g) (hk : P.SmoothOn ⊤ k)
    (he : ∀ x,k x = f x * g x) (S : Field (Current a.domain) a.dim) :
    currentField (a.scalarOn hk) S =
      currentField (a.scalarOn hf) (currentField (a.scalarOn hg) S) := by
  apply a.scaled_ext
  intro η
  rw [action_currentField,action_currentField,action_currentField]
  apply congrArg
  apply a.test_ext
  intro x hx
  rw [a.ev_scaled hk hx,a.ev_scaled hg hx,a.ev_scaled hf hx,he,mul_smul,smul_comm]

theorem current_scale_const (hf : P.SmoothOn ⊤ f) (z : ℂ) (he : ∀ x,f x = z)
    (S : Field (Current a.domain) a.dim) : currentField (a.scalarOn hf) S = z • S := by
  apply a.scaled_ext
  intro η
  rw [action_currentField,map_smul,LinearMap.smul_apply,← map_smul]
  apply congrArg
  apply a.test_ext
  intro x hx
  rw [map_smul,a.ev_scaled hf hx,he]

end Display

end Presentation

end HolBundle

end ANNS.ChapterIII.ComplexGeometry
