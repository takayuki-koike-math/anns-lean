module

public import ANNS.ChapterIII.ConeSheetStalk
public import ANNS.ChapterIII.ConeAxisPull
public import ANNS.ChapterIII.AxisAway

/-! # ANNS III.2.68. The function z is a simple prime equation at every nonzero point of the line -/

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

theorem axis_parameter_prime (w : H 2) (hw : w 0 = 0) : Prime (Node.parameter w 0) := by
  let p : (Node.B 0).base := ⟨w,(Node.axis_support 0).ge hw⟩
  let : IsDomain ((Node.B 0).presheaf.stalk p) :=
    Components.domain (R := (Node.B 0).object) (p := p) ⟨1,Node.axis_pure 0 p⟩
  have hn := nonZeroDivisors.ne_zero (param_regular w 0)
  apply (Ideal.span_singleton_prime hn).mp
  rw [← Node.axis_ideal,show (Node.B 0).atPoint w = RingHom.ker ((Node.B 0).germRestrict p)
    from ((Node.B 0).germRestrict_ker p).symm]
  exact RingHom.ker_isPrime _

theorem z_prime (p : X.space) (hp : p ∈ line) (hv : p ≠ vertex) : Prime (germ p 2) := by
  obtain ⟨w,rfl⟩ := onto p
  have hw := mt (pi_zero w).mpr hv
  have hz := (above_line w).mp hp
  have ht : w 1 ≠ 0 := by
    intro h
    apply hw
    funext i
    fin_cases i
    · exact hz
    · exact h
  apply (MulEquiv.prime_iff (Sheet.stalkEquiv w hw)).mp
  change Prime (sharp coverMap w (germ (π w) 2))
  rw [z_mul]
  let := ((corollary_2_5 Node.A.manifold).2 w).2.1
  have hz' := axis_parameter_prime w hz
  apply (Ideal.span_singleton_prime (mul_ne_zero hz'.ne_zero (Node.parameter_unit 1 w ht).ne_zero)).mp
  rw [Ideal.span_singleton_mul_right_unit (Node.parameter_unit 1 w ht)]
  exact (Ideal.span_singleton_prime hz'.ne_zero).mpr hz'

theorem transverse_ne (p : X.space) (hp : p ∈ line) (hv : p ≠ vertex) :
    transverse p ≠ 1 := by
  rw [along p hp,← positive_one (LocalRing X p),ne_eq,same_positive,associated_one_iff_isUnit]
  exact (z_prime p hp hv).not_isUnit

end QuadraticCone

end ANNS.ChapterIII.ComplexGeometry
