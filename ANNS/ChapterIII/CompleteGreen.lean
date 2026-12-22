module

public import ANNS.ChapterIII.CutoffStrongLimit
public import ANNS.ChapterIII.GreenGraphDensity

/-! # ANNS III.2.107. Weak Green identities, joint and individual, for the Chern operators on complete manifolds -/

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

open WithLp
set_option backward.defeqAttrib.useBackward true

theorem green_D (hg : g.Complete) : Green T.toPair := by
  obtain ⟨E⟩ := exhaustion g P hg
  refine green_of_cutoffs (P := T.toPair) (embed_dense g h _ _)
    (E.action h k l) (E.action h p q) (fun i ↦ scalarTest (E.terms i).smooth p q)
    (E.strong h) (E.strong h) (fun i ↦ T.cutoff_D (E.terms i))
    (fun i u ↦ (scalarMap_apply g h (E.terms i).toMultiplier u).symm) radius_zero ?_
  exact fun i ↦ T.gradient_D (E.terms i) (E.small i) (radius_pos i).le

theorem green_B (hg : g.Complete) : Green T.toPair.dual := by
  obtain ⟨E⟩ := exhaustion g P hg
  refine green_of_cutoffs (P := T.toPair.dual) (embed_dense g h _ _)
    (E.action h p q) (E.action h k l) (fun i ↦ scalarTest (E.terms i).smooth k l)
    (E.strong h) (E.strong h) (fun i ↦ T.cutoff_B (E.terms i))
    (fun i u ↦ (scalarMap_apply g h (E.terms i).toMultiplier u).symm) radius_zero ?_
  exact fun i ↦ T.gradient_B (E.terms i) (E.small i) (radius_pos i).le

omit [MeasurableSpace X] [BorelSpace X] [SigmaCompactSpace X] [T2Space X] in
theorem two_errors {F G : Type*} [NormedAddCommGroup F] [NormedAddCommGroup G]
    {s t : F} {u v : G} {C : ℝ} (h₁ : ‖s-t‖ ≤ C) (h₂ : ‖u-v‖ ≤ C) :
    ‖toLp 2 (s,u) - toLp 2 (t,v)‖ ≤ 2 * C := by
  have hp := (norm_nonneg _).trans h₁
  rw [prod_norm_eq_of_L2,Real.sqrt_le_iff]
  refine ⟨by positivity,?_⟩
  change ‖s-t‖ ^ 2 + ‖u-v‖ ^ 2 ≤ _
  nlinarith [pow_le_pow_left₀ (norm_nonneg _) h₁ 2,pow_le_pow_left₀ (norm_nonneg _) h₂ 2]

theorem green_both {i j : ℕ} (S : ChernPart g h i j p q) (hg : g.Complete) :
    Green (T.toPair.joint S.toPair.dual rfl) := by
  obtain ⟨E⟩ := exhaustion g P hg
  have hz : Tendsto (fun m ↦ 2 * radius m) atTop (𝓝 0) := by
    simpa only [mul_zero] using radius_zero.const_mul 2
  refine green_of_cutoffs (P := T.toPair.joint S.toPair.dual rfl) (embed_dense g h p q)
    (fun m ↦ both (E.action h k l m) (E.action h i j m)) (E.action h p q)
    (fun m ↦ scalarTest (E.terms m).smooth p q)
    (E.strong_both h) (E.strong h) (fun m ↦ T.cutoff_joint (E.terms m) S)
    (fun m u ↦ (scalarMap_apply g h (E.terms m).toMultiplier u).symm) hz ?_
  intro m u
  rw [mul_assoc]
  exact two_errors (T.gradient_D (E.terms m) (E.small m) (radius_pos m).le u)
    (S.gradient_B (E.terms m) (E.small m) (radius_pos m).le u)

end ChernPart

end DisplayProbe

end Hodge

end Presentation

end HolBundle

end ANNS.ChapterIII.ComplexGeometry
