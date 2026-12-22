module

public import ANNSUedaBridge.PolynomialDescent

/-! # ANNS IV.3.7. Each coefficient group embeds in analytic cohomology -/

@[expose] public section
open Set Function TopologicalSpace Filter Topology
namespace ANNS.ChapterIV.JetTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 880000
set_option synthInstance.maxHeartbeats 270000
set_option Elab.async false
open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
open ANNS.ChapterIII ANNS.ChapterIII.FiberExpansion ANNS.ChapterIII.FiberExpansion.Line
namespace LinearTube

set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 6400
open AlgebraicGeometry ANNS.ChapterII ANNS.ChapterII.Ringed
open Descent Descent.Frame OrderedCech OrderedCech.Comparison
open Set Function
open scoped Topology
attribute [local instance] OrderedCech.has_ext
open ComplexGeometry ComplexGeometry.AnalyticGeometry
open Potentials.FlatLines
open ANNS.ChapterIII.UedaEstimate.Cech
open Filter ComplexTangent HolBundle
open UedaEstimate UedaEstimate.Cech UedaEstimate.Bundle Laurent
open scoped Bundle
variable {X : TopCat.{0}} {B : ComplexGeometry.Atlas X} {V : X → Type}
  [∀ x, AddCommGroup (V x)] [∀ x, Module ℂ (V x)]
  [TopologicalSpace (_root_.Bundle.TotalSpace (H 1) V)]
variable (P : HolBundle.Presentation B V 1)
variable {A D : Opens ℂ} {x : X} {w : ℂ}
variable (u : P.I → Torus) {z : Total V} {a : Edges P.U Torus}
variable {i j : P.I}
open scoped ANNS.ChapterIII.SectionTopology

variable [T2Space X] [SecondCountableTopology X]
variable (h : P.IsUnitaryFlat) (r : Radial A)
variable {F G : P.I → P.I → X → ℂ → ℂ} {s : P.I → X → ℂ → ℂ}
variable (p : Represents P a)
variable {m : ℕ} (l : PlaneCover P)
open ANNS.NonnegativeCohomology ANNS.ChapterIII.Bumping
open scoped ANNS.ChapterIII.SectionTopology.Cech
attribute [local instance] Scalar.models
open Kazama
attribute [local instance] oneScalars


namespace Powers
open PolynomialLift
local notation "S₀" => Line.baseSpace (B := B)

variable {n : ℕ}

def insertClass (l : PlaneCover P) (n : ℕ) : Group P u p n →ₗ[ℂ] Germ P :=
  (germ P 0).comp (extend P u h (radial 0) p l n)

theorem insert_at (i : ℕ) (v : Group P u p n) :
    insertClass P u h p l n v = germ P i (extend P u h (radial i) p l n v) := by
  rw [insertClass,LinearMap.comp_apply,← move P (Nat.zero_le i),
    extend_restrict P u h (radial 0) p l v (radial i)]

theorem insert_cycles (i : ℕ) (z : rows P u p n) :
    insertClass P u h p l n (projection P u p l n z) =
      germ P i (firstClass P u h (radial i) p (cycle P u p (stageDisc i) z)) := by
  rw [insert_at P u h p l i,extend_projection,onDisc_apply]

theorem insert_injective (n : ℕ) : Injective (insertClass P u h p l n) := by
  intro x y e
  have d : insertClass P u h p l n (x-y) = 0 := by rw [map_sub,e,sub_self]
  rw [insert_at P u h p l 0] at d
  obtain ⟨j,w,z⟩ := (vanishes P 0 _).mp d
  rw [extend_restrict P u h (radial 0) p l _ (radial j)] at z
  exact sub_eq_zero.mp ((injective P u h (radial j) p l n) (z.trans (map_zero _).symm))

end Powers
end LinearTube
end
end ANNS.ChapterIV.JetTopology
