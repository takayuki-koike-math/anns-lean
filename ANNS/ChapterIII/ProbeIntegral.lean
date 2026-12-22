module

public import ANNS.ChapterIII.ChartDensityRead

/-! # ANNS III.2.107. Testing the Riemannian density against a scalar probe -/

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

omit [T2Space X] in
theorem exchange (a : P.Inside ⊤) (f : X → ℂ) (hf : Continuous f)
    (hs : ∀ x ∉ a.val.base, f x = 0) (G : H a.val.dim → ℂ)
    (he : G =ᵐ[MeasureTheory.volume] clip a
      (fun z ↦ (factor g a.val.e z : ℂ) * f (a.val.e.symm z))) :
    (∫ x,f x ∂dV g) = ∫ z,G z := by
  rw [integral_congr_ae he,clip,integral_indicator a.val.domain.isOpen.measurableSet,
    ← setIntegral_eq_integral_of_forall_compl_eq_zero hs,
    integral_subset g a.val.admitted a.val.base.isOpen.measurableSet a.val.source hf.stronglyMeasurable]
  rfl

namespace Window

variable (W : Window a) (φ : 𝓢(H a.val.dim,ℂ))

theorem read_probe (v : Tests P p q) (hs : Supported v.val (tsupport W.small.val))
    (u : Tests P p q) :
    ⟪embed g h p q u,embed g h p q (scalarTest (W.smooth φ) p q v)⟫_ℂ =
      ⟪read g h W.small.compact W.small.within_base v hs (embed g h p q u),
        φ.toLp 2 MeasureTheory.volume⟫_ℂ := by
  rw [embed_inner,l2,L2.inner_def]
  refine exchange g a _ (point_continuous _ _ _ _) (fun x hx ↦ ?_) _ ?_
  · rw [scalarTest_val,point_multiple,point_off g h (Or.inl hs)
      (fun h ↦ hx (W.small.within_base h)),mul_zero]
  filter_upwards [read_ae g h W.small.compact W.small.within_base v hs u,
    φ.coeFn_toLp 2 MeasureTheory.volume] with z hz ht
  rw [hz,ht,RCLike.inner_apply]
  by_cases hr : z ∈ a.val.domain
  · rw [clip_in _ hr,clip_in _ hr,scalarTest_val,point_multiple]
    change φ z * conj ((factor g a.val.e z : ℂ) * point g h u.val v.val (a.val.e.symm z)) = _
    rw [map_mul,Complex.conj_ofReal,← point_symm]
    by_cases he : a.val.e.symm z ∈ tsupport W.small.val
    · rw [show W.lift φ (a.val.e.symm z) = φ z from (W.lift_eq φ hr he).eq_of_nhds]
      ring
    · rw [point_off g h (Or.inl hs) he,mul_zero,mul_zero,mul_zero,mul_zero]
  rw [clip_out _ hr,clip_out _ hr,map_zero,mul_zero]

end Window

end DisplayProbe

end Hodge

end Presentation

end HolBundle

end ANNS.ChapterIII.ComplexGeometry
