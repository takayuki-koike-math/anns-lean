module

public import ANNS.ChapterIII.ConeLine
public import ANNS.ChapterIII.ConeTransverse
public import ANNS.ChapterIII.SinglePrimeDivisor
public import ANNS.ChapterIII.AnalyticSingleton

/-! # ANNS III.2.68. The prime D and the codimension of the singular locus on the reduced cone. -/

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
open Coherence ANNS.ChapterII.SheafModules

variable {R T : LocRingSpC} {x : R.space} {U V W : Opens R.space} {n m k : ℕ}

namespace QuadraticCone

open Atlas AnalyticGeometry AnalyticGeometry.Dimension AnalyticGeometry.Fractions
open AnalyticGeometry.LocalEquation
open QuotientCoherence (germAt)
open scoped nonZeroDivisors ENat

open AnalyticGeometry.Codimension Principal Reduction

theorem singular_set : Reduction.singular X = {vertex} :=
  Set.ext Sheet.singular_iff

theorem singular_codim : Codimension.codim X (Reduction.singular X) = 2 := by
  rw [singular_set]
  have hd : ofGerm X vertex (setGerm X vertex {vertex}) = (0 : ℕ) := by
    rw [ofGerm,point_ideal,Nat.cast_zero]
    exact ringKrullDim_eq_zero_of_isField (Ideal.Quotient.field _).toIsField
  have h : PureCodim X {vertex} 2 := by
    rintro _ rfl
    exact Codimension.atPoint_eq (pure.2 vertex) hd
  simpa using h.global_eq (singleton_nonempty vertex)

theorem line_prime : Weil.IsPrimeDivisor X QuadraticCone.line :=
  ⟨analytic_line,irreducible_line,fun p hp ↦
    Codimension.atPoint_eq (pure.2 p) (smooth_line p hp).dimension⟩

def linePrime : Weil.Component X := ⟨QuadraticCone.line,line_prime⟩
def D : Weil.Divisor X := single linePrime

theorem coeff_D (P : Weil.Component X) : D.val P = if P = linePrime then 1 else 0 :=
  single_apply _ _

end QuadraticCone

end ANNS.ChapterIII.ComplexGeometry
