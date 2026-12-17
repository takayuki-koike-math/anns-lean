module

public import ANNS.ChapterIII.PrimitiveOverlap
public import ANNS.ChapterII.ContinuousAtlasLog

/-! # ANNS III.2.22. The actual continuous cocycle of a holomorphic line bundle -/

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

variable (L : Presentation A V 1)

open Bidegree Bidegree.WithFrame
open scoped TensorProduct

variable {U T R : Opens X} {p q : ℕ}

open Bidegree.WithFrame.Connection

open OrderedCech OrderedCech.Comparison OrderedCech.TopologicalComparison
open ExponentialSequence
attribute [local instance] OrderedCech.has_ext

namespace Display

variable {L} (a b : L.Display)

def transitionUnit (x : X) : ℂˣ :=
  if h : a.coefficient b 0 0 x ≠ 0 then Units.mk0 _ h else 1

theorem unit_value (ha : x ∈ a.base) (hb : x ∈ b.base) :
    (a.transitionUnit b x : ℂ) = a.coefficient b 0 0 x := by
  rw [transitionUnit,dite_eq_left (Metric.coeff_ne a b ha hb)]
  rfl

theorem unit_continuous : ContinuousOn (a.transitionUnit b) (a.base ∩ (b.base : Set X)) := by
  rw [continuousOn_iff_continuous_domRestrict,Units.continuous_iff]
  have hc : ContinuousOn (a.coefficient b 0 0) (a.base ∩ (b.base : Set X)) :=
    fun _ hx ↦ (a.coefficient_good b 0 0 hx.1 hx.2).continuousAt.continuousWithinAt
  have hd : Continuous fun x : ↥((a.base : Set X) ∩ b.base) ↦
      (a.transitionUnit b x : ℂ) := by
    simp_rw [show ∀ x : ↥((a.base : Set X) ∩ b.base), (a.transitionUnit b x : ℂ) =
      a.coefficient b 0 0 x from fun x ↦ a.unit_value b x.property.1 x.property.2]
    exact continuousOn_iff_continuous_domRestrict.mp hc
  refine ⟨hd,?_⟩
  simp only [Set.domRestrict,Units.val_inv_eq_inv_val]
  exact hd.inv₀ (fun x ↦ Units.ne_zero _)

end Display

def frameCocycle : CousinData.Cocycle L.Display X ℂˣ where
  U a := a.base
  isOpen_U a := a.base.isOpen
  cover := L.displays_cover
  transition a b := a.transitionUnit b
  continuousOn_transition a b := a.unit_continuous b
  cocycle a b c x ha hb hc := by
    apply Units.ext
    rw [Units.val_mul,a.unit_value b ha hb,b.unit_value c hb hc,a.unit_value c ha hc,
      a.coefficient_comp b c hb,Fin.sum_univ_one]


end Presentation

end HolBundle


end ANNS.ChapterIII.ComplexGeometry
