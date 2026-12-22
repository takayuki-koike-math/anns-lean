module

public import ANNS.ChapterIII.CompactDivisorMetric

/-! # ANNS III.2.146. Smoothness of the squared norm logarithm away from the support -/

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

omit [T2Space X] [SecondCountableTopology X] in
theorem val_good {E : Cartier.Divisor A.object} (hE : Effective E)
    (u : Equation E) (hx : x ∈ u.domain) : A.Good (valD hE u) x := by
  let r : A.Ring u.domain := Cartier.Twist.coefficient hE u.defines
  exact Atlas.section_good r (fun y => (Atlas.value r y).symm.trans
    (DivisorMetric.section_value E hE u y).symm) hx

omit [T2Space X] [SecondCountableTopology X] in
theorem log_smooth {f : X → ℂ} (hf : A.Good f x) (hn : f x ≠ 0) :
    A.RealCAt ∞ (fun y => Real.log (‖f y‖ ^ 2)) x := by
  let a := A.chart x
  have hd : AnalyticAt ℂ (f ∘ a.e.symm) (a.e x) := hf
  have he : (f ∘ a.e.symm) (a.e x) ≠ 0 := by rw [comp_apply,a.e.left_inv (A.mem x)]; exact hn
  have hs : ContDiffAt ℝ ∞ (f ∘ a.e.symm) (a.e x) := hd.contDiffAt.restrict_scalars ℝ
  exact ((hs.norm ℝ he).pow 2).log
    (pow_ne_zero _ (norm_ne_zero_iff.mpr he))

theorem part_off (hx : x ∉ Weil.support D) :
    x ∉ Weil.support (toWeil A.manifold (part A.manifold D)) := by
  rintro ⟨P,hp,he⟩
  exact hx ⟨P,mt (part_zero _ _ _) hp,he⟩

theorem neg_off (hx : x ∉ Weil.support D) :
    x ∉ Weil.support (toWeil A.manifold (part A.manifold (-D))) := by
  rintro ⟨P,hp,he⟩
  exact hx ⟨P,fun h => hp (part_zero _ _ P (neg_eq_zero.mpr h)),he⟩

theorem logD_smooth (hx : x ∉ Weil.support D) : A.RealCAt ∞ (logD D g) x := by
  let e := part_eff A.manifold D
  let k := part_eff A.manifold (-D)
  let eqn := parts A.manifold D
  let u := PairFrame.atPoint (part A.manifold D) (part A.manifold (-D)) x
  let d := inFrame eqn u (A.chart x) (A.admits_chart x)
  have hy : x ∈ d.base := ⟨A.mem x,PairFrame.at_mem _ _ _⟩
  have hn := val_off e u.num hy.2.1 (part_off D hx)
  have hm := val_off k u.den hy.2.2 (neg_off D hx)
  have hg := log_smooth (val_good e u.num hy.2.1) hn
  have hf := log_smooth (val_good k u.den hy.2.2) hm
  have hw := (g.smooth_weight d).contDiffAt (d.domain.isOpen.mem_nhds (d.to_domain hy))
  unfold RealCAt RealCIn at hg hf ⊢
  apply ((hg.sub hf).sub hw).congr_of_eventuallyEq
  have ht := (A.chart x).e.tendsto_symm (A.mem x)
  filter_upwards [ht.eventually (d.base.isOpen.eventually_mem hy),
    ht.eventually ((val_good e u.num hy.2.1).continuousAt.eventually_ne hn),
    ht.eventually ((val_good k u.den hy.2.2).continuousAt.eventually_ne hm)] with z hz hu hv
  exact log_in_frame e k eqn g u (A.chart x) (A.admits_chart x) hz hu hv

end ANNS.ChapterIII.ComplexGeometry.DivisorMetric.CompactSupport