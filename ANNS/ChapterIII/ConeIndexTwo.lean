module

public import ANNS.ChapterIII.ConeWeilCriterion

/-! # ANNS III.2.68. The Weil divisor of the ruling has Cartier index exactly two at the vertex. -/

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

open AnalyticGeometry.Cartier AnalyticGeometry.Cartier.Pullback AnalyticGeometry.Cartier.Puncture

open SmoothPart

/-- Realizability on Ω, tested by equality of Weil divisors on its smooth locus. -/
def ComesFrom (Ω : Opens X.space) (L : Weil.Divisor X) : Prop :=
  ∃ d : Section X Ω, fromCartier Ω d = fromWeil Ω L

def QCartier (Ω : Opens X.space) (L : Weil.Divisor X) : Prop :=
  ∃ m : ℤ, 0 < m ∧ ComesFrom Ω (m • L)

variable {Ω : Opens X.space}

theorem index_two (h : vertex ∈ Ω) (m : ℤ) :
    ComesFrom Ω (m • D) ↔ 2 ∣ m := by
  rw [ComesFrom,← even_iff h m]
  exact exists_congr fun d ↦ represents_iff Ω d m

theorem obstruction_weil (h : vertex ∈ Ω) : ¬ ComesFrom Ω D := by
  simpa using (mt (index_two h 1).mp (by decide))

theorem no_meromorphic_unit (h : vertex ∈ Ω) (f : (M X Ω)ˣ) :
    fromCartier Ω (principal X Ω f) ≠ fromWeil Ω D :=
  fun e ↦ obstruction_weil h ⟨_,e⟩

theorem div_x (Ω : Opens X.space) :
    fromCartier Ω (restrict le_top doubleLine) = fromWeil Ω ((2 : ℤ) • D) :=
  (represents_iff Ω _ 2).mpr (double_equation Ω)

theorem q_cartier (Ω : Opens X.space) : QCartier Ω D :=
  ⟨2,by decide,_,div_x Ω⟩

theorem example_2_68 :
    IsComplexSpace X ∧ Reduced X ∧ Pure X 2 ∧
    Reduction.singular X = {vertex} ∧ Codimension.codim X (Reduction.singular X) = 2 ∧
    Weil.IsPrimeDivisor X QuadraticCone.line ∧
    (∀ Ω : Opens X.space, vertex ∈ Ω → ¬ ComesFrom Ω D) ∧
    Effective doubleLine ∧ fromCartier ⊤ doubleLine = fromWeil ⊤ ((2 : ℤ) • D) ∧
    QCartier ⊤ D :=
  ⟨space,reduced,pure,singular_set,singular_codim,line_prime,fun _ h ↦ obstruction_weil h,
    effective,div_x ⊤,q_cartier ⊤⟩

end QuadraticCone

end ANNS.ChapterIII.ComplexGeometry
