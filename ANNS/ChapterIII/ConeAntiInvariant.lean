module

public import ANNS.ChapterIII.ConeSign
public import ANNS.ChapterIII.BasedGermMap

/-! # ANNS III.2.68. An invariant meromorphic unit cannot cut out one copy of the axis at the origin -/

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

theorem sign_param (i : Fin 2) : based fixed (Node.parameter 0 i) = -Node.parameter 0 i := by
  change based fixed (germAt P (U := ⊤) trivial (Node.coord i)) =
    -germAt P (U := ⊤) trivial (Node.coord i)
  rw [based_germ]
  exact (congrArg (germAt P (U := ⊤) (x := (0 : H 2)) trivial) (neg_coord i)).trans
    (map_neg _ _)

theorem no_odd_unit (u : (LocalRing P (0 : H 2))ˣ) : based fixed u.val ≠ -u.val := by
  intro he
  have e := congrArg (P.germValue (0 : H 2)) he
  rw [based_residue,map_neg] at e
  have hz := (u.isUnit.map (P.germValue (0 : H 2))).ne_zero
  apply hz
  have h : 2 * P.germValue (0 : H 2) u.val = 0 := by
    rw [two_mul,← eq_neg_iff_add_eq_zero]
    exact e
  exact (mul_eq_zero.mp h).resolve_left two_ne_zero

theorem obstruction (q : Fiber X (π 0)) :
    ¬ Carries (sharp coverMap (0 : H 2)) q (positive (param_regular 0 0)) := by
  rintro ⟨a,b,_,_,ha,hb,_,he⟩
  have e := div_eq_iff_eq_mul.mp he
  rw [← positive_mul (param_regular 0 0) hb] at e
  obtain ⟨u,hu⟩ := ((same_positive ha _).mp e).symm
  have hk := congrArg (based fixed) hu
  rw [map_mul,map_mul,sign_param,invariant fixed coverMap covers,
    invariant fixed coverMap covers,neg_mul,neg_mul,← hu,neg_eq_iff_eq_neg,← mul_neg] at hk
  apply no_odd_unit u
  let := ((corollary_2_5 Node.A.manifold).2 (0 : H 2)).2.1
  exact mul_left_cancel₀ (nonZeroDivisors.ne_zero (mul_mem (param_regular 0 0) hb)) hk

end QuadraticCone

end ANNS.ChapterIII.ComplexGeometry
