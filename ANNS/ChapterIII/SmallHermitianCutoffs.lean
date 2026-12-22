module

public import ANNS.ChapterIII.PartitionFriedrichs
public import ANNS.ChapterIII.HermitianCompleteness
public import ANNS.ChapterIII.ExtendedSmallCutoffs

/-! # ANNS III.2.107. Transferring the gradient estimate to centered holomorphic coordinates -/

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

open Manifold
open scoped Bundle
set_option synthInstance.maxSize 65536
set_option backward.defeqAttrib.useBackward true

def Small (ε : ℝ) (f : X → ℝ) : Prop :=
  ∀ (x : X) (v : H n),
    |fderiv ℝ (f ∘ (b.coord x).symm) (b.coord x x) v| ^ 2 ≤
      ε^2 * OneOne.g (g.val x) v v

variable [T2Space X] [SigmaCompactSpace X]

theorem small_cutoffs (P : Presentation A V r) (hg : g.Complete)
    (hK : IsCompact K) {ε : ℝ} (hε : 0 < ε) :
    ∃ c : Cutoff P, (∀ y, c.val y ∈ Set.Icc 0 1) ∧
      (∀ y ∈ K, c.val y = 1) ∧ Small g ε c.val := by
  let := b.charted
  let := b.real ∞
  let := g.bundle
  have := g.smooth_bundle
  let := g.lengthSpace
  have := g.length_compatible
  have : CompleteSpace X := hg
  obtain ⟨f,hf,hc,h₀,h₁,hg'⟩ :=
    ExtendedCutoff.complete_small_cutoffs (G := H n) hK hε
  refine ⟨⟨f,smooth_weight P b hf,hc⟩,h₀,h₁,fun x v ↦ ?_⟩
  let u : TangentSpace 𝓘(ℝ,H n) x := (tangentSpaceCastModel 𝓘(ℝ,H n) x).symm v
  have he := (ExtendedCutoff.grad (G := H n) f x).le_of_opNorm_le (hg' x) u
  rw [ExtendedCutoff.grad_chart (hf.mdifferentiable (by simp) x),Real.norm_eq_abs] at he
  have hv := pow_le_pow_left₀ (abs_nonneg _) he 2
  rw [mul_pow,← real_inner_self_eq_norm_sq,g.bundle_eq] at hv
  exact hv

end DisplayProbe

end Hodge

end Presentation

end HolBundle

end ANNS.ChapterIII.ComplexGeometry
