module

public import ANNS.ChapterIII.FormScalarAction

/-! # ANNS III.2.19. Multiplication by a smooth function on an open subset. -/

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

/-- Smoothness of a scalar function tested on every display, restricted to U. -/
def SmoothOn (U : Opens X) (f : X → ℂ) : Prop :=
  ∀ a : P.Inside U, ContDiffOn ℝ ∞ (f ∘ a.val.e.symm) (a.val.domain : Set _)

namespace SmoothOn

variable {P} {f : X → ℂ} (hf : P.SmoothOn U f)

def read (a : P.Inside U) : Scalar a.val.domain :=
  ofSmooth (f ∘ a.val.e.symm) (hf a)

theorem read_eq (a : P.Inside U) {z : H a.val.dim} (hz : z ∈ a.val.domain) :
    (hf.read a).val z = f (a.val.e.symm z) := (ofSmooth_eq _ _ hz).eq_of_nhds

theorem change (a b : P.Display) (ha : a.base ≤ U) (hb : b.base ≤ U)
    (h : a.base ≤ b.base) :
    hf.read ⟨a,ha⟩ = (a.substitution b h).scalarMap (hf.read ⟨b,hb⟩) := by
  apply scalar_ext
  intro z hz
  rw [hf.read_eq _ hz,(a.substitution b h).scalarMap_apply _ hz,
    hf.read_eq _ ((a.substitution b h).2 hz)]
  exact congrArg f (b.e.left_inv (b.source (h (a.from_domain hz)))).symm

def form : P.BaseForm U where
  val a := scalar _ (hf.read a)
  change a b ha hb h := by rw [pull_scalar,hf.change a b ha hb h]

def mul (v : P.Form U p q) : P.Form U p q :=
  ⟨(hf.form.wedge (P.asMixed U p q v)).val, (hf.form.wedge (P.asMixed U p q v)).property,
    fun a ha i ↦ by
      have he := wedge_degree (scalar_degree (hf.read ⟨a,ha⟩)) (v.property.2 a ha i)
      rw [Nat.zero_add,Nat.zero_add] at he
      exact he⟩

end SmoothOn

end Presentation

end HolBundle


end ANNS.ChapterIII.ComplexGeometry
