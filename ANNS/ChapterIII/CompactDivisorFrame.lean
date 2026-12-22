module

public import ANNS.ChapterIII.CompactDivisorAdapted
public import ANNS.ChapterIII.LogNormBranch
public import ANNS.ChapterIII.PluriharmonicParts

/-! # ANNS III.2.146. The canonical meromorphic section is a holomorphic frame away from the divisor -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 220000

open Set Filter Function
open scoped Topology Classical
namespace ANNS.ChapterIII.ComplexGeometry.DivisorMetric.CompactSupport

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open AlgebraicGeometry ANNS.ChapterII ANNS.ChapterII.Ringed ComplexTangent
open AnalyticGeometry AnalyticGeometry.Integration.Lelong
open Plurisubharmonic Plurisubharmonic.Poles Plurisubharmonic.Representation
open MeasureTheory
open scoped ContDiff Manifold ComplexOrder ComplexConjugate
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 5400
variable {n : ℕ} {Ω : Opens (H n)} {f : H n → ℂ}

open HolBundle HolBundle.Presentation
open KodairaEmbedding (Global ev evalFrame eval_good eval_zero_iff)
variable {X : Type} [TopologicalSpace X] {A : Atlas X} {L : HolBundle.Object A 1}
    (s : Global L) (h : L.data.Metric) (a b : L.data.Display) {x : X}


open Atlas Cartier Cartier.Twist PairFrame
variable [T2Space X] [SecondCountableTopology X] (D : Weil.Divisor A.object)
    (g g' : (divisorBundle D).data.Metric)

theorem section_good (hx : x ∉ Weil.support D) :
    (divisorBundle D).data.Good (representative D) x := by
  let e := part_eff A.manifold D
  let k := part_eff A.manifold (-D)
  let eqn := parts A.manifold D
  let u := PairFrame.atPoint (part A.manifold D) (part A.manifold (-D)) x
  have hy : x ∈ u.domain := PairFrame.at_mem _ _ _
  have hm := val_off k u.den hy.2 (neg_off D hx)
  have ht : A.Good (PairFrame.ratio e k u) x := by
    let a := A.chart x
    have hi : AnalyticAt ℂ (valD e u.num ∘ a.e.symm) (a.e x) := val_good e u.num hy.1
    have hj : AnalyticAt ℂ (valD k u.den ∘ a.e.symm) (a.e x) := val_good k u.den hy.2
    exact hi.div hj (by rw [a.e.left_inv (A.mem x)];exact hm)
  apply ((divisorBundle D).data.good_iff (i:=u.toEquation eqn) hy).mpr
  apply good_pi.mpr
  intro j
  rw [Subsingleton.elim j 0]
  apply ht.congr
  filter_upwards [u.domain.isOpen.eventually_mem hy] with y hz
  exact (meromorphic_read e k eqn u hz).symm

variable (d : (divisorBundle D).data.Display)

def coordinate (y : X) := d.frame.read y (representative D y) 0

theorem coord_good (hx : x ∈ d.base) (hn : x ∉ Weil.support D) : A.Good (coordinate D d) x :=
  good_pi.mp ((d.frame.good_iff (d.valid hx)).mp (section_good D hn)) 0

theorem coord_ne (hx : x ∈ d.base) (hn : x ∉ Weil.support D) : coordinate D d x ≠ 0 := by
  intro h
  apply off_support D hn
  rw [Metric.frame_span d hx (representative D x),show d.frame.read x (representative D x) 0 = 0 from h,zero_smul]

theorem size_formula (hx : x ∈ d.base) :
    size D g x = ‖coordinate D d x‖ ^ 2 * g.lengthSq d x := by
  apply Complex.ofReal_injective
  rw [size_coe,g.pair_line d hx,Complex.ofReal_mul,Complex.ofReal_pow,Complex.mul_conj']
  rfl

theorem weight_off (hx : x ∈ d.base) (hu : size D g x = 1) :
    g.weight d x = Real.log (‖coordinate D d x‖ ^ 2) := by
  have hp := congrArg Real.log hu
  rw [size_formula D g d hx,Real.log_one] at hp
  have ht : ‖coordinate D d x‖ ^ 2 ≠ 0 := by
    rw [size_formula D g d hx] at hu
    exact left_ne_zero_of_mul_eq_one hu
  rw [Real.log_mul ht (g.lengthSq_pos d hx).ne'] at hp
  exact (eq_neg_of_add_eq_zero_left hp).symm

end ANNS.ChapterIII.ComplexGeometry.DivisorMetric.CompactSupport