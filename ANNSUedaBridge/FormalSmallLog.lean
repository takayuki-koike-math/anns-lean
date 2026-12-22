module

public import ANNSUedaBridge.FormalRatios

/-! # ANNS IV.6.15, arbitrary dimension. Eliminating integral periods on every triple overlap -/

@[expose] public section
open Set Function TopologicalSpace Filter Topology
namespace ANNS.ChapterIV.JetTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1760000
set_option synthInstance.maxHeartbeats 270000
set_option Elab.async false

open CategoryTheory Opposite
open ANNS.ChapterII Ringed ANNS.ChapterIII ComplexGeometry AnalyticGeometry
open Coherence ThickModel QuotientCoherence
open scoped Classical
open RossiTest
namespace FormalPrinciple
variable {X : Type} [TopologicalSpace X] {L : ComplexGeometry.Atlas X}
    {x : X} {f g : X → ℂ} {U V : Opens X} {Z : Set X} {n : ℕ}

variable {I K : Type} {J : DefiningIdeal L.object}

namespace Transition
variable {P : Transition L I}

variable {a : Frame P J n}

namespace Lift
variable {i j k : I} (s : Lift a i) (t : Lift a j) (r : Lift a k)

def small (z : ℂ) : Prop := z ∈ Complex.slitPlane ∧ ‖Complex.log z‖ < 1

theorem near_one (h : L.Good f x) (e : f x = 1) :
    ∀ᶠ y in 𝓝 x,small (f y) := by
  have g : f x ∈ Complex.slitPlane := by rw [e]; exact Complex.one_mem_slitPlane
  have l : ‖(Complex.log ∘ f) x‖ < 1 := by simp [e]
  exact (h.continuousAt.eventually (Complex.isOpen_slitPlane.eventually_mem g)).and
    ((good_log h g).continuousAt.norm.eventually (gt_mem_nhds l))

def logarithm : X → ℂ := Complex.log ∘ s.ratio t

theorem log_hol (hs : x ∈ s.V) (ht : x ∈ t.V) (h : small (s.ratio t x)) :
    L.Good (s.logarithm t) x :=
  good_log (s.ratio_good t hs ht) h.1

theorem log_zero (hx : x ∈ J.support) (hs : x ∈ s.V) (ht : x ∈ t.V) :
    s.logarithm t x = 0 := by rw [logarithm,Function.comp_apply,s.ratio_one t hx hs ht,Complex.log_one]

theorem exp_log (hs : x ∈ s.V) (ht : x ∈ t.V) :
    Complex.exp (s.logarithm t x) = s.ratio t x := Complex.exp_log (s.ratio_ne t hs ht)

theorem log_law (hs : x ∈ s.V) (ht : x ∈ t.V) (hr : x ∈ r.V)
    (b : small (s.ratio t x)) (c : small (t.ratio r x)) :
    s.logarithm t x + t.logarithm r x = s.logarithm r x := by
  let u := s.logarithm t x + t.logarithm r x
  have m : ‖u‖ < Real.pi :=
    lt_of_le_of_lt (norm_add_le _ _) ((add_lt_add b.2 c.2).trans
      (by linarith [Real.pi_gt_three]))
  have h := abs_lt.mp ((Complex.abs_im_le_norm u).trans_lt m)
  have v : Complex.exp u = s.ratio r x :=
    (Complex.exp_add _ _).trans ((congrArg₂ (· * ·) (s.exp_log t hs ht)
      (t.exp_log r ht hr)).trans (s.ratio_law t r hs ht hr))
  exact (Complex.log_exp h.1 h.2.le).symm.trans (congrArg Complex.log v)

end Lift
end Transition
end FormalPrinciple
end
end ANNS.ChapterIV.JetTopology
