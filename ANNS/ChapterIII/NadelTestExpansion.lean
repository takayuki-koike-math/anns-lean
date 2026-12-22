module

public import ANNS.ChapterIII.NadelReadTest
public import ANNS.ChapterIII.PlateauFrame

/-! # ANNS III.2.135. Expanding a test on a single bundle display -/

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


variable {d : P.Inside ⊤} (hc : IsCompact S) (hd : S ⊆ d.val.base)
    (c : Cut d) (he : ∀ y ∈ S,c.val y = 1) {v : Tests P p q} (hv : Supported v.val S)


include hc hd he hv

omit [MeasurableSpace X] [BorelSpace X] [SigmaCompactSpace X] [T2Space X] in
theorem density_expansion (u : Tests P p q) (z : H d.val.dim) :
    ∑ i : Slot d.val.dim 1 p q, fieldCoeff g h d (fun x => atFibre g h p q x u) i z *
      densityTest g h hc hd hv (c.test i) z = clip d (densityRead g h d v u) z := by
  by_cases hz : z ∈ d.val.domain
  · let y : d.val.domain := ⟨z,hz⟩
    have ht (j : Tests P p q) : densityTest g h hc hd hv j z =
        (factor g d.val.e z : ℂ) *
          ⟪atFibre g h p q (d.val.e.symm z) v,atFibre g h p q (d.val.e.symm z) j⟫_ℂ := by
      rw [atFibre_inner]
      exact clip_in _ hz
    rw [clip_in _ hz]
    by_cases hs : d.val.e.symm z ∈ S
    · have hu := congrArg (fun w => (factor g d.val.e z : ℂ) *
        ⟪atFibre g h p q (d.val.e.symm y) v,w⟫_ℂ) (local_basis g h c y (he _ hs) u)
      simp only [inner_sum,inner_smul_right,Finset.mul_sum] at hu
      rw [atFibre_inner] at hu
      refine Eq.trans ?_ hu.symm
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [ht,show fieldCoeff g h d (fun x => atFibre g h p q x u) i z =
          coord i (values u.val d y) from (fieldCoeff_in g h d _ i y).trans
            (coefficientAt_apply g h d i y u)]
      exact mul_left_comm _ _ _
    · simp only [ht,atFibre_off g h hv hs,inner_zero_left,mul_zero,Finset.sum_const_zero]
      exact ((densityRead_fn g h hv u).vanish _ hz hs).symm
  · simp only [fieldCoeff,dite_eq_right hz,zero_mul,Finset.sum_const_zero,clip_out _ hz]


end Nadel

end Hodge

end Presentation

end HolBundle

end ANNS.ChapterIII.ComplexGeometry
