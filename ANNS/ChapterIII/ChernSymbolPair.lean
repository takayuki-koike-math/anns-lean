module

public import ANNS.ChapterIII.ChernCommutator

/-! # ANNS III.2.107. Metric pairing of the commutator in a local trivialization -/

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

namespace DisplayProbe

open TensorProduct


open scoped SchwartzMap
open Friedrichs LineDeriv
variable {a : P.Inside ⊤}

variable [MeasurableSpace X] [BorelSpace X] [SigmaCompactSpace X] [T2Space X]

namespace ChernPart

variable {g h} {l : ℕ} (T : ChernPart g h p q k l)

theorem comm_point {f : X → ℂ} (hf : P.SmoothOn ⊤ f) (u : Tests P p q)
    (v : Tests P k l) (a : P.Inside ⊤) (z : a.val.domain) :
    point g h (T.comm hf u).val v.val (a.val.e.symm z) =
      ∑ d : RealSlot a.val.dim, fderiv ℝ (f ∘ a.val.e.symm) z (axis d) *
        entry g h a z (wedgeDir T.side d (values u.val a z)) (values v.val a z) := by
  rw [entry_point g h _ _ a z,T.comm_values,principal]
  simp only [map_sum,map_smul,LinearMap.sum_apply,LinearMap.smul_apply,smul_eq_mul]

omit [MeasurableSpace X] [BorelSpace X] [SigmaCompactSpace X] [T2Space X] in
theorem conj_derivative (W : Window a) (φ : 𝓢(H a.val.dim,ℂ)) (z : a.val.domain)
    (hz : a.val.e.symm z ∈ tsupport W.small.val) (d : RealSlot a.val.dim) :
    conj (fderiv ℝ ((fun x ↦ conj (W.lift φ x)) ∘ a.val.e.symm) z (axis d)) =
      (∂_{axis d} φ) z := by
  have he : ((fun x ↦ conj (W.lift φ x)) ∘ a.val.e.symm) =ᶠ[𝓝 z.val]
      Complex.conjCLE.toContinuousLinearMap ∘ (φ : H a.val.dim → ℂ) :=
    (W.lift_eq φ z.property hz).mono fun _ h ↦ congrArg conj h
  have hm := Complex.conjCLE.toContinuousLinearMap.hasFDerivAt.comp z.val
    (φ.differentiableAt (x := z.val)).hasFDerivAt
  rw [he.fderiv_eq,hm.fderiv]
  exact starRingEnd_self_apply (fderiv ℝ φ z.val (axis d))

end ChernPart

end DisplayProbe

end Hodge

end Presentation

end HolBundle

end ANNS.ChapterIII.ComplexGeometry
