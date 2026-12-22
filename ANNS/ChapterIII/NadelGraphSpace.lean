module

public import ANNS.ChapterIII.NadelLinearCurrent

/-! # ANNS III.2.135. The weighted current complex as a subcomplex on every open set -/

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
    [TopologicalSpace (TotalSpace (H 1) V)]

namespace Presentation

variable (P : Presentation A V 1)

open Bidegree Bidegree.WithFrame
open scoped TensorProduct

variable {U T R : Opens X} {p q : ℕ}

open Bidegree.WithFrame.Connection Bidegree.FiberHodge OneOne
open scoped ComplexOrder ComplexConjugate

variable {P} {b : A.Pure n} (g : Fundamental.Metric b)

namespace Hodge

namespace Nadel

open MeasureTheory HodgeVolume
open scoped InnerProductSpace

variable (h : P.Metric)
set_option backward.defeqAttrib.useBackward true

variable (k l : P.Metric)
set_option maxRecDepth 4096


open Multiplier.Growth Plurisubharmonic Plurisubharmonic.Representation
variable {s : P.SingularMetric} {φ ε : X → ℝ} {χ : ℝ → ℝ}

variable [MeasurableSpace X] [BorelSpace X] [SigmaCompactSpace X] [T2Space X]
    {v : X → ℝ} {w : ∀ x,Fibre g h n (q+1) x}
open L2Existence
open scoped LinearPMap

open DisplayProbe
open LocalDolbeault Positivity TensorProduct
variable {S : Set X} {a : ℕ → P.Metric} {f : ∀ x,Fibre g h p q x}


variable {w' : ∀ x,Fibre g h p q x}
open scoped ENNReal


variable {T T' : P.CurrentForm U p q} (ha : IncreasesTo g a s)

include ha in
theorem weighted_add (ht : Weighted g h s T) (ht' : Weighted g h s T') :
    Weighted g h s (T+T') := by
  intro x hx
  obtain ⟨W,i,f,hx₁,hf,hm,h₁⟩ := ht x hx
  obtain ⟨W',j,w,hx₂,hw,hm',h₂⟩ := ht' x hx
  have hF : FiniteFieldMass g h s f := ⟨hf,hm⟩
  have hW : FiniteFieldMass g h s w := ⟨hw,hm'⟩
  have hL := hF.add hW ha
  refine ⟨W ⊓ W',inf_le_of_left_le i,f+w,⟨hx₁,hx₂⟩,hL.meas,hL.loc,?_⟩
  rw [map_add]
  exact describes_add g h ha hF hW (describes_restrict g h h₁ inf_le_left)
    (describes_restrict g h h₂ inf_le_right)

include ha in
theorem weighted_smul (c : ℂ) (ht : Weighted g h s T) : Weighted g h s (c • T) := by
  intro x hx
  obtain ⟨W,i,f,hx₁,hf,hm,h₁⟩ := ht x hx
  have hF : FiniteFieldMass g h s f := ⟨hf,hm⟩
  have hL := hF.smul (continuous_const (y := c))
  refine ⟨W,i,_,hx₁,hL.meas,hL.loc,?_⟩
  rw [map_smul]
  exact describes_smul g h ha hF h₁ c

/-- The sheaf Lʰₚ,ᵩ in the proof of Nadel vanishing. The choice of
    increasing sequence supplies a bound for the weight. The membership
    condition itself is independent of that sequence. -/
def graphSpace (ha : IncreasesTo g a s) (U : Opens X) (p q : ℕ) :
    Submodule ℂ (P.CurrentForm U p q) where
  carrier := {v | Weighted g h s v ∧ Weighted g h s (P.currentDbar U p q v)}
  add_mem' hv hw := ⟨weighted_add g h ha hv.1 hw.1,
    by rw [map_add]; exact weighted_add g h ha hv.2 hw.2⟩
  zero_mem' := ⟨weighted_zero g h s U _ _, by rw [map_zero]; exact weighted_zero g h s U _ _⟩
  smul_mem' c _ hv := ⟨weighted_smul g h ha c hv.1,
    by rw [map_smul]; exact weighted_smul g h ha c hv.2⟩

def graphRestrict (ha : IncreasesTo g a s) (p q : ℕ) (i : R ≤ U) :
    graphSpace g h ha U p q →ₗ[ℂ] graphSpace g h ha R p q :=
  (P.restrictCurrent p q i).restrict (fun _ hv =>
    ⟨restrict_weighted g h hv.1 i,restrict_weighted g h hv.2 i⟩)

def graphD (ha : IncreasesTo g a s) (U : Opens X) (p q : ℕ) :
    graphSpace g h ha U p q →ₗ[ℂ] graphSpace g h ha U p (q+1) :=
  (P.currentDbar U p q).restrict (fun v hv =>
    ⟨hv.2,by rw [P.currentDbar_square v]; exact weighted_zero g h s U _ _⟩)


end Nadel

end Hodge

end Presentation

end HolBundle

end ANNS.ChapterIII.ComplexGeometry
