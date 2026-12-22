module

public import ANNS.ChapterIII.DolbeaultDistributionRegular

/-! # ANNS III.2.120. Exact and coexact smooth forms with the end degrees included -/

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
variable [MeasurableSpace X] [BorelSpace X] [SigmaCompactSpace X] [T2Space X]


set_option backward.defeqAttrib.useBackward true
open GraphCore L2Existence
open scoped LinearPMap

open DisplayProbe
set_option maxRecDepth 4096

open scoped ENNReal
set_option maxHeartbeats 2100000

open FormTopology Dolbeault
variable [CompactSpace X] (D : Cover P) (p q : ℕ)


def previous (P : Presentation A V r) (p : ℕ) :
    ∀ q, P.Form ⊤ p (q-1) →ₗ[ℂ] P.Form ⊤ p q
  | 0 => 0
  | q+1 => P.dbar ⊤ p q

def dagger (g : Fundamental.Metric b) (h : P.Metric) (p q : ℕ) :
    P.Form ⊤ p (q+1) →ₗ[ℂ] P.Form ⊤ p q :=
  (compactTests P p q).symm.toLinearMap.comp ((testB g h p q).comp
    (compactTests P p (q+1)).toLinearMap)

abbrev exactForms (P : Presentation A V r) (p q : ℕ) := (previous P p q).range
abbrev coexactForms := (dagger g h p q).range

omit [MeasurableSpace X] [BorelSpace X] [SigmaCompactSpace X] in
theorem dagger_mixed (v : P.Form ⊤ p (q+1)) :
    P.asMixed ⊤ p q (dagger g h p q v) = antiDag g h ⊤ (P.asMixed ⊤ p (q+1) v) := rfl

omit [MeasurableSpace X] [BorelSpace X] [SigmaCompactSpace X] [CompactSpace X] [T2Space X] in
theorem exact_zero : exactForms P p 0 = ⊥ := by
  rw [exactForms,previous,LinearMap.range_zero]

omit [MeasurableSpace X] [BorelSpace X] [SigmaCompactSpace X] in
theorem coexact_top : coexactForms g h p n = ⊥ := by
  rw [coexactForms,LinearMap.range_eq_bot]
  apply LinearMap.ext
  intro v
  have hv : v = 0 := P.asMixed_injective ⊤ p (n+1) (by
    rw [map_zero]
    exact degree_vanish b (v := P.asMixed ⊤ p (n+1) v) v.property.2 (Or.inr (by omega)))
  rw [hv,map_zero,map_zero]

theorem exact_eq : exactForms P p q = FrechetHodge.Exact (dolComplex g h D p) q := by
  cases q <;> rfl

theorem coexact_eq : coexactForms g h p q = FrechetHodge.Coexact (dolComplex g h D p) q :=
  rfl

def Orthogonal (U V : Submodule ℂ (P.Form ⊤ p q)) : Prop :=
  ∀ u ∈ U, ∀ v ∈ V, l2 g h (P.asMixed ⊤ p q u) (P.asMixed ⊤ p q v) = 0

theorem perpendicular {U V : Submodule ℂ (P.Form ⊤ p q)}
    (he : FrechetHodge.Perp (dolComplex g h D p) q U V) :
    Orthogonal g h p q U V := by
  intro u hu v hv
  have H := inner_eq_zero_symm.mp (he u hu v hv)
  change ⟪embed g h p q (compactTests P p q v),embed g h p q (compactTests P p q u)⟫_ℂ = 0 at H
  rw [embed_inner] at H
  exact H

end Hodge

end Presentation

end HolBundle

end ANNS.ChapterIII.ComplexGeometry
