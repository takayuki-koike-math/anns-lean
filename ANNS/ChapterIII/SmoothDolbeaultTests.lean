module

public import ANNS.ChapterIII.TypedNakano

/-! # ANNS III.2.107. The compact test complex in a fixed bidegree -/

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

open Bidegree.WithFrame.Connection Bidegree.FiberHodge OneOne
open scoped ComplexOrder ComplexConjugate

variable {P} {b : A.Pure n} (g : Fundamental.Metric b)

namespace Hodge

variable (P) (U : Opens X)

variable {P U}
open MeasureTheory HodgeVolume
variable {K : Set X}

variable (h : P.Metric)

open scoped InnerProductSpace

theorem values_add (v w : P.MixedForm U) (a : P.Inside U) (z : a.val.domain) :
    values (v+w) a z = values v a z + values w a z :=
  funext fun i ↦ map_add _ (v.val a i) (w.val a i)

theorem values_smul (v : P.MixedForm U) (c : ℂ) (a : P.Inside U) (z : a.val.domain) :
    values (c • v) a z = c • values v a z :=
  funext fun i ↦ map_smul _ c (v.val a i)

theorem values_zero (a : P.Inside U) (z : a.val.domain) :
    values (0 : P.MixedForm U) a z = 0 :=
  funext fun _ ↦ map_zero (Bidegree.evaluate a.val.domain z)

theorem compact_zero (P : Presentation A V r) (U : Opens X) :
    Compact (0 : P.MixedForm U) :=
  ⟨∅,isCompact_empty,fun a z _ ↦ values_zero a z⟩

theorem Compact.add {u v : P.MixedForm U} (hu : Compact u) (hv : Compact v) :
    Compact (u+v) := by
  obtain ⟨K,hk,he⟩ := hu
  obtain ⟨L,hl,hf⟩ := hv
  refine ⟨K ∪ L,hk.union hl,fun a z ht ↦ ?_⟩
  rw [values_add,he _ _ (fun h ↦ ht (Or.inl h)),hf _ _ (fun h ↦ ht (Or.inr h)),add_zero]

theorem Compact.smul {u : P.MixedForm U} (hu : Compact u) (c : ℂ) : Compact (c • u) := by
  obtain ⟨K,hk,he⟩ := hu
  exact ⟨K,hk,fun a z hz ↦ by rw [values_smul,he a z hz,smul_zero]⟩

def tests (P : Presentation A V r) (p q : ℕ) : Submodule ℂ (P.MixedForm ⊤) where
  carrier := {u | P.ofDegree p q u.val ∧ Compact u}
  zero_mem' := ⟨fun _ _ _ ↦ Submodule.zero_mem _,compact_zero _ _⟩
  add_mem' hu hv :=
    ⟨fun a ha i ↦ Submodule.add_mem _ (hu.1 a ha i) (hv.1 a ha i),hu.2.add hv.2⟩
  smul_mem' c _ hu :=
    ⟨fun a ha i ↦ Submodule.smul_mem _ c (hu.1 a ha i),hu.2.smul c⟩

abbrev Tests (P : Presentation A V r) (p q : ℕ) := ↥(tests P p q)

theorem test_degree (u : Tests P p q) : P.ofDegree p q u.val.val := u.property.1

theorem test_compact (u : Tests P p q) : Compact u.val := u.property.2

end Hodge

end Presentation

end HolBundle

end ANNS.ChapterIII.ComplexGeometry
