module

public import ANNS.ChapterIII.ExcessDolbeault
public import ANNS.ChapterIII.CurvatureNakanoScalar
public import ANNS.ChapterIII.DolbeaultUnderlying

/-! # ANNS III.2.119. Kodaira vanishing for the actual sheaf of sections of the canonical twist in pure dimension -/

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

set_option maxRecDepth 4096
set_option maxHeartbeats 1900000
open Fundamental

open Dolbeault
variable [T2Space X] [CompactSpace X] (b : A.Pure n)

include b in
theorem kodaira_dol (hp : h.IsPositive) (q : ℕ) :
    Subsingleton (Dol P n (q+1)) := by
  by_cases e : q+1 ≤ n
  · let := borel X
    let : BorelSpace X := ⟨rfl⟩
    have H := top_bounds (curvatureMetric h hp b) h e
    rw [gamma_curvature] at H
    exact vanishing_of_bound _ h (curvatureMetric_kahler h hp b) (by positivity) H
  exact dol_excess b (.inr (lt_of_not_ge e))

variable (L : Object A 1) (k : L.data.Metric)

/-- The line with fibre ΛⁿT*X ⊗ L and its holomorphic transition functions. -/
abbrev canonicalTwist := Tangent.valued b n L

theorem kodaira_linear (hp : k.IsPositive) (q : ℕ) (hq : 1 ≤ q) :
    Subsingleton (sheafH (canonicalTwist b L).data q) := by
  obtain ⟨s,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show q ≠ 0 by omega)
  have := kodaira_dol (b := b) k hp s
  exact (dolbeaultIso b L n (s+1)).surjective.subsingleton

theorem theorem_2_119_pure (hp : k.IsPositive) :
    Cartan.PositiveVanishing (canonicalTwist b L).sheaf := by
  intro q hq
  obtain ⟨s,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show q ≠ 0 by omega)
  have := kodaira_dol (b := b) k hp s
  exact (Cartan.vanishing_iff _ _).mpr
    (additiveComparison b (Tangent.omegaEncoding b n L) (s+1)).surjective.subsingleton

end Hodge

end Presentation

end HolBundle

end ANNS.ChapterIII.ComplexGeometry
