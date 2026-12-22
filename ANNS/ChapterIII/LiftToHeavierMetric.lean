module

public import ANNS.ChapterIII.RatioRieszBound

/-! # ANNS III.2.113. The exact image of restriction to a lighter line metric -/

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

open MeasureTheory HodgeVolume
open scoped InnerProductSpace

variable (h : P.Metric)
set_option backward.defeqAttrib.useBackward true

variable (k l : P.Metric)
set_option maxRecDepth 4096

variable [MeasurableSpace X] [BorelSpace X] [SigmaCompactSpace X] [T2Space X]
open L2Existence
open scoped LinearPMap

variable {h k} (e : Lighter h k)

theorem lowerL2_injective (p q : ℕ) : Injective (lowerL2 g e p q) := by
  intro u v huv
  apply ext_inner_left ℂ
  refine (embed_dense g k p q).induction ?_ ?_
  · rintro _ ⟨w,rfl⟩
    rw [← ratio_test_back g k h w,lowerL2_pair g e,lowerL2_pair g e,huv]
  · exact isClosed_eq (continuous_id.inner continuous_const)
      (continuous_id.inner continuous_const)

theorem lift_exists {u : L2Forms g h p q} (hi : Integrable (scaledMass g h k u) (dV g)) :
    ∃ x : L2Forms g k p q,lowerL2 g e p q x = u := by
  obtain ⟨x,hx,_⟩ := lift_dual g e (u := u)
    (integral_nonneg (μ := dV g) (scaledMass_nonnegative g h k u)) (lift_test_bound g h k hi)
  exact ⟨x,hx⟩

theorem scaledMass_of_lower (v : L2Forms g k p q) :
    Integrable (scaledMass g h k (lowerL2 g e p q v)) (dV g) ∧
      (∫ x,scaledMass g h k (lowerL2 g e p q v) x ∂dV g) = ‖v‖ ^ 2 := by
  have he : scaledMass g h k (lowerL2 g e p q v) =ᵐ[dV g]
      (fun x ↦ ‖sectionOf g k v x‖ ^ 2) := lowerL2_reverse_density g e v
  obtain ⟨hi,hn⟩ := Represents.square g k (sectionOf_rep g k v)
  exact ⟨hi.congr he.symm,(integral_congr_ae he).trans hn⟩

theorem lift_iff (u : L2Forms g h p q) :
    u ∈ Set.range (lowerL2 g e p q) ↔ Integrable (scaledMass g h k u) (dV g) := by
  constructor
  · rintro ⟨v,rfl⟩
    exact (scaledMass_of_lower g e v).1
  · exact lift_exists g e

end Hodge

end Presentation

end HolBundle

end ANNS.ChapterIII.ComplexGeometry
