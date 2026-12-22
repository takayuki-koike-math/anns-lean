module

public import ANNSUedaBridge.PolynomialBoundary

/-! # ANNS IV.3.7. An actual linear map from the derived group in every nonnegative weight -/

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

def choose (l : PlaneCover P) (n : ℕ) : Group P u p n →ₗ[ℂ] rows P u p n :=
  (LinearMap.exists_rightInverse_of_surjective (projection P u p l n)
    (LinearMap.range_eq_top.mpr (onto P u p l n))).choose

theorem right (v : Group P u p n) : projection P u p l n (choose P u p l n v) = v :=
  LinearMap.congr_fun (LinearMap.exists_rightInverse_of_surjective (projection P u p l n)
    (LinearMap.range_eq_top.mpr (onto P u p l n))).choose_spec v

def extend (l : PlaneCover P) (n : ℕ) : Group P u p n →ₗ[ℂ] HOne P A :=
  (onDisc P u h r p n).comp (choose P u p l n)

theorem extend_projection (z : rows P u p n) :
    extend P u h r p l n (projection P u p l n z) = onDisc P u h r p n z := by
  rw [extend,LinearMap.comp_apply,← sub_eq_zero,← map_sub,onDisc_zero P u h r p l,
    map_sub,right,sub_self]

theorem recover (v : Group P u p n) :
    Line.coeff P u h r p l (extend P u h r p l n v) n = v :=
  (readback_class P u h r p l _).trans (right P u p l v)

theorem vanish_other (v : Group P u p n) (e : m ≠ n) :
    Line.coeff P u h r p l (extend P u h r p l n v) m = 0 :=
  readback_off P u h r p l _ e

theorem extend_restrict (v : Group P u p n) (s : Radial D) (i : D ≤ A) :
    restrictOne P i (extend P u h r p l n v) = extend P u h s p l n v := by
  rw [extend,LinearMap.comp_apply,onDisc_apply,first_restrict P u h r p _ s i]
  rfl

theorem injective (n : ℕ) : Injective (extend P u h r p l n) :=
  (show LeftInverse (fun z => Line.coeff P u h r p l z n) (extend P u h r p l n)
    from recover P u h r p l).injective

end Powers
end LinearTube
end
end ANNS.ChapterIV.JetTopology
