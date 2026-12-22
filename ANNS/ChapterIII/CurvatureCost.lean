module

public import ANNS.ChapterIII.WeightedCauchyIntegral

/-! # ANNS III.2.108. Measuring data against the actual Nakano form -/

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
variable [MeasurableSpace X] [BorelSpace X] [SigmaCompactSpace X] [T2Space X]


open Finset
variable {u v : L2Forms g h p q} {f w : (x : X) → Fibre g h p q x}

def charge (a : Tests P p q) (x : X) : ℝ :=
  (point g h (nakano g h ⊤ a.val) a.val x).re

theorem charge_integrable (a : Tests P p q) : Integrable (charge g h a) (dV g) :=
  (show Integrable (point g h (nakano g h ⊤ a.val) a.val) (dV g) from
    point_integrable g h (Or.inr (test_compact a))).re

theorem charge_energy (hg : g.Kahler) (a : Tests P p (q+1)) :
    (∫ x,charge g h a x ∂dV g) ≤ ‖embed g h p (q+2) (testD P p (q+1) a)‖ ^ 2 +
      ‖embed g h p q (testB g h p q a)‖ ^ 2 := by
  rw [embed_norm_sq,embed_norm_sq]
  exact estimate_real g h hg (test_compact a)

/-- Pointwise domination of the pairing by a nonnegative integrable density
times the curvature form. The sharp choice will be the inverse curvature. -/
structure Cost (u : L2Forms g h p q) (ρ : X → ℝ) : Prop where
  nonneg : ∀ x, 0 ≤ ρ x
  integrable : Integrable ρ (dV g)
  curvature : ∀ a : Tests P p q, ∀ x, 0 ≤ charge g h a x
  bound : ∀ a : Tests P p q, ∀ᵐ x ∂dV g, ‖⟪sectionOf g h u x,atFibre g h p q x a⟫_ℂ‖ ^ 2 ≤
    ρ x * charge g h a x

theorem cost_estimate {u : L2Forms g h p (q+1)} {ρ : X → ℝ}
    (hg : g.Kahler) (hu : Cost g h u ρ) (a : Tests P p (q+1)) :
    ‖⟪u,embed g h p (q+1) a⟫_ℂ‖ ^ 2 ≤
      (∫ x,ρ x ∂dV g) * (‖embed g h p (q+2) (testD P p (q+1) a)‖ ^ 2 +
        ‖embed g h p q (testB g h p q a)‖ ^ 2) := by
  obtain ⟨hi,he⟩ := Represents.pair g h (sectionOf_rep g h u) (represents_test g h a)
  rw [← he]
  exact (L2Existence.weighted_cauchy hi hu.integrable (charge_integrable g h a)
    hu.nonneg (hu.curvature a) (hu.bound a)).trans
      (mul_le_mul_of_nonneg_left (charge_energy g h hg a) (integral_nonneg hu.nonneg))

end Hodge

end Presentation

end HolBundle

end ANNS.ChapterIII.ComplexGeometry
