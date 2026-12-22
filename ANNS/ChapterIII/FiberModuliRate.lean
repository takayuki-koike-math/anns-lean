module

public import ANNS.ChapterIII.FiberIntrinsicRate

/-! # ANNS III.2.206–208. Intrinsic approximation rate without an auxiliary choice of metric in the statement -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2150000
set_option synthInstance.maxHeartbeats 220000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
namespace ANNS.ChapterIII.FiberExpansion.Overlap

set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 6200
open ANNS.ChapterII OrderedCech OrderedCech.Comparison OrderedCech.TopologicalComparison
open Set Function
open scoped Topology
attribute [local instance] OrderedCech.has_ext
open UedaEstimate UedaEstimate.Cech
variable {X : TopCat.{0}} {I J G : Type} [AddCommGroup G]
variable {U : I → Opens X} {V : J → Opens X}
variable {a b : Edges U Torus} {f g : I → X → ℂ}
open Laurent ComplexGeometry Filter
variable {A D : Opens ℂ} {W Z : Opens X} {B : Atlas X} {x : X} {w : ℂ}
variable {F G : X → ℂ → ℂ} {s t : I → X → ℂ → ℂ} {n : ℤ}
variable {F₁ F₂ : I → I → X → ℂ → ℂ} {l : I → I → X → ℂ}
variable {b₀ : ℤ → I → X → ℂ}
attribute [local instance] realModule
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {φ : Class X ℝ →ₗ[ℝ] E} {d R : ℝ} {c : Class X Torus}

structure Coordinates (X : TopCat.{0}) where
  dim : ℕ
  equiv : Class X ℝ ≃ₗ[ℝ] EuclideanSpace ℝ (Fin dim)
  width : ℝ
  larger : Larger equiv.toLinearMap width

variable [CompactSpace X] [T2Space X] (B : Atlas X)

def coordinates : Coordinates X := by
  choose n e D h using (fun _ : Unit => UedaEstimate.Cech.distance_data B)
  exact ⟨n (),e (),D (),h ()⟩

def distanceSequence (c : Class X Torus) :=
  distances (coordinates B).equiv.toLinearMap (coordinates B).width c

def approximation (c : Class X Torus) := Rate.alpha (distanceSequence B c)

theorem sequence_data (hn : ¬ IsOfFinAddOrder c) : Rate.Data (distanceSequence B c) :=
  distance_data (B := B) (coordinates B).equiv (coordinates B).larger hn

theorem approximation_eq (hn : ¬ IsOfFinAddOrder c) (e : Class X ℝ ≃ₗ[ℝ] E)
    (hd : Larger e.toLinearMap d) : approximation B c = Rate.alpha (distances e.toLinearMap d c) :=
  intrinsic (B := B) (coordinates B).equiv (coordinates B).larger e hd hn

theorem approximation_bound (hn : ¬ IsOfFinAddOrder c) :
    0 ≤ approximation B c ∧ approximation B c ≤ 1 :=
  ⟨(sequence_data B hn).nonneg,(sequence_data B hn).le_one⟩

end ANNS.ChapterIII.FiberExpansion.Overlap
