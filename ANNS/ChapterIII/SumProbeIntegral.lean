module

public import ANNS.ChapterIII.ProbeIntegral

/-! # ANNS III.2.107. Integrating a finite decomposition into scalar L² pairings -/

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

variable {I : Type} [Fintype I]

omit [T2Space X] in
theorem sum_exchange (a : P.Inside ⊤) (f : X → ℂ) (hf : Continuous f)
    (hs : ∀ x ∉ a.val.base, f x = 0) (R S : I → L a.val.dim)
    (u v : I → H a.val.dim → ℂ)
    (hR : ∀ i, R i =ᵐ[MeasureTheory.volume] clip a (u i))
    (hS : ∀ i, S i =ᵐ[MeasureTheory.volume] v i)
    (he : ∀ z ∈ a.val.domain, (factor g a.val.e z : ℂ) * f (a.val.e.symm z) =
      ∑ i,v i z * conj (u i z)) :
    (∫ x,f x ∂dV g) = ∑ i, ⟪R i,S i⟫_ℂ := by
  simp only [L2.inner_def]
  rw [← integral_finsetSum _ (fun i _ ↦ L2.integrable_inner (𝕜 := ℂ) (R i) (S i))]
  refine exchange g a f hf hs _ ?_
  filter_upwards [ae_all_iff.mpr hR,ae_all_iff.mpr hS] with z hr hs'
  by_cases hz : z ∈ a.val.domain
  · rw [clip_in _ hz,he _ hz]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [RCLike.inner_apply,hr i,hs' i,clip_in _ hz]
  rw [clip_out _ hz]
  exact Finset.sum_eq_zero fun i _ ↦ by rw [hr i,clip_out _ hz,inner_zero_left]

end DisplayProbe

end Hodge

end Presentation

end HolBundle

end ANNS.ChapterIII.ComplexGeometry
