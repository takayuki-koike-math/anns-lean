module

public import ANNS.ChapterIII.DisplayPlateau

/-! # ANNS III.2.107. Decomposing a global real-valued cutoff into local frame multipliers -/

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

structure Cutoff (P : Presentation A V r) where
  val : X → ℝ
  smooth : P.SmoothOn ⊤ (fun y ↦ (val y : ℂ))
  compact : HasCompactSupport val

namespace Cutoff
variable (c : Cutoff P)

def toMultiplier : Multiplier P where
  val y := c.val y
  smooth := c.smooth
  compact := c.compact.comp_left (g := Complex.ofReal) Complex.ofReal_zero

theorem split [SigmaCompactSpace X] [T2Space X] (b : A.Pure n) :
    ∃ (ι : Type) (_ : Fintype ι) (d : ι → P.Inside ⊤) (W : ∀ i, Window (d i)),
      ∀ x, c.toMultiplier.val x = ∑ i, (W i).small.toMultiplier.val x := by
  let := b.charted
  let := b.real ∞
  let U (a : P.Inside ⊤) := (a.val.base : Set X)
  obtain ⟨Q⟩ := CompactSmoothPartition.exists_of_isCompact (E := H n) c.compact (U := U)
    (fun a ↦ a.val.base.isOpen) (fun y _ ↦ mem_iUnion.mpr (inside P (U := ⊤)
      (show y ∈ (⊤ : Opens X) from trivial)))
  let f (i : Q.Index) : X → ℝ := fun y ↦ Q.weight i y * c.val y
  have hs (i : Q.Index) : P.SmoothOn ⊤ (fun y ↦ (f i y : ℂ)) := by
    intro a
    simp only [f,Complex.ofReal_mul]
    exact (smooth_weight P b (Q.weight i).contMDiff a).mul (c.smooth a)
  have he (i : Q.Index) : tsupport (f i) ⊆ tsupport (Q.weight i) :=
    closure_mono (fun x hx ↦ fun hz ↦ hx (show Q.weight i x * c.val x = 0 by rw [hz,zero_mul]))
  let w : ∀ i, Cut (Q.chart i) := fun i ↦
    ⟨f i,hs i,(Q.compact i).of_isClosed_subset (isClosed_tsupport _) (he i),
      (he i).trans (Q.subordinate i)⟩
  choose W hW using fun i ↦ window_exists b (w i)
  refine ⟨Q.Index,inferInstance,Q.chart,W,fun x ↦ ?_⟩
  simp only [hW,Cut.toMultiplier,w,f,toMultiplier,← Complex.ofReal_sum,← Finset.sum_mul]
  by_cases ht : x ∈ tsupport c.val
  · rw [Q.sum_eq_one x ht,one_mul]
  rw [image_eq_zero_of_notMem_tsupport ht,mul_zero]

end Cutoff

end DisplayProbe

end Hodge

end Presentation

end HolBundle

end ANNS.ChapterIII.ComplexGeometry
