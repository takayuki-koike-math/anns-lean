module

public import ANNS.ChapterIII.AxisDivisor
public import ANNS.ChapterIII.CubicFinite
public import ANNS.ChapterIII.HypersurfaceDimension

/-! # ANNS III.2.68. The reduced quadratic cone in affine three-space and its vertex -/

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

abbrev A := plain 3
abbrev P := Node.A.object

abbrev z (i : Fin 3) : A.Ring ⊤ :=
  A.ofGood ⊤ (fun p ↦ p i) (fun _ _ ↦ plain_iff.mpr (Oka.Grauert.Coordinate.analytic_coord i _))

def equation : A.Ring ⊤ := z 0 * z 1 - z 2 ^ 2

def cone : Set (H 3) := {p | p 0 * p 1 = p 2 ^ 2}

theorem analytic : A.AnalyticSubset cone := by
  intro p
  refine ⟨⊤,trivial,1,fun _ ↦ equation,fun q ↦ ?_⟩
  rw [Fin.forall_fin_one]
  exact (sub_eq_zero (a := q.val 0 * q.val 1) (b := q.val 2 ^ 2)).symm

abbrev J := A.vanishing cone
abbrev X := J.object

theorem support : J.support = cone := vanishing_support analytic
theorem space : IsComplexSpace X := vanishing_space analytic
theorem reduced : Reduced X := A.vanishing_reduced cone

abbrev point (p : X.space) : H 3 := J.j p
def vertex : J.base := ⟨(0 : H 3),by rw [support]; change (0 : ℂ) * 0 = 0 ^ 2; ring⟩

theorem relation (p : X.space) : point p 0 * point p 1 = point p 2 ^ 2 :=
  (show point p ∈ cone from support ▸ (show point p ∈ J.support from p.property))

def coordinate (i : Fin 3) : Sections X.space ⊤ :=
  J.restriction ⊤ (z i)

theorem value (i : Fin 3) (p : X.space) : X.value (U := ⊤) ⟨p,trivial⟩ (coordinate i) =
    point p i := (J.value_restrict (U := ⊤) ⟨p,trivial⟩ (z i)).trans (Atlas.value (z i) ⟨_,trivial⟩)

def line : Set X.space := {p | point p 0 = 0 ∧ point p 2 = 0}

theorem on_line (p : X.space) : p ∈ line ↔ point p 0 = 0 := by
  refine ⟨And.left,fun h ↦ ⟨h,?_⟩⟩
  have e := relation p
  rw [h,zero_mul] at e
  exact eq_zero_of_pow_eq_zero e.symm

theorem cover (p : X.space) (h : p ≠ vertex) : point p 0 ≠ 0 ∨ point p 1 ≠ 0 := by
  by_contra! h0
  have hz := ((on_line p).mpr h0.1).2
  apply h
  apply Subtype.ext
  change point p = (0 : H 3)
  funext i
  fin_cases i
  · exact h0.1
  · exact h0.2
  · exact hz

end QuadraticCone

end ANNS.ChapterIII.ComplexGeometry
