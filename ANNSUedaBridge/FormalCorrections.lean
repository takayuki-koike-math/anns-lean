module

public import ANNSUedaBridge.FormalNormalize

/-! # ANNS IV.6.15, arbitrary dimension. Higher order local frames and their logarithmic corrections -/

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

variable {F : Completed P J} {i j : I}
    {s : Lift (F.frame 0) i} {t : Lift (F.frame 0) j}

/-- The quotient of the chosen local units is one on the support. This is
the only step that uses compatibility between different orders. -/
theorem same_value (s : Lift (F.frame 0) i) (r : Lift (F.frame n) i)
    (hx : x ∈ J.support) (hs : x ∈ s.V) (hr : x ∈ r.V) : r.f x = s.f x :=
  (r.value hx hr).trans ((F.eval_eq i x hx (s.le hs) n).trans (s.value hx hs).symm)

structure Correction (s : Lift (F.frame 0) i) (n : ℕ) where
  high : Lift (F.frame n) i
  sub : high.V ≤ s.V
  small : ∀ x ∈ high.V,Lift.small (high.f x / s.f x)

theorem correct (s : Lift (F.frame 0) i) (n : ℕ) (hx : x ∈ J.support) (hs : x ∈ s.V) :
    ∃ u : Correction s n,x ∈ u.high.V := by
  obtain ⟨r,k⟩ := (F.frame n).near i hx (s.le hs)
  have e : (r.f/s.f) x = 1 := by
    rw [Pi.div_apply,same_value s r hx hs k,div_self (s.ne _ hs)]
  have g := Lift.near_one (good_div (r.hol x k) (s.hol x hs) (s.ne _ hs)) e
  obtain ⟨U,w,o,p⟩ := mem_nhds_iff.mp
    (((s.V.isOpen.eventually_mem hs).and (r.V.isOpen.eventually_mem k)).and g)
  refine ⟨⟨r.res ⟨U,o⟩ (fun _ h => (w h).1.2),fun _ h => (w h).1.1,
    fun _ h => (w h).2⟩,p⟩

namespace Correction
variable (u : Correction s n)

def log : X → ℂ := Complex.log ∘ (u.high.f / s.f)

theorem regular (h : x ∈ u.high.V) : L.Good u.log x :=
  good_log (good_div (u.high.hol x h) (s.hol _ (u.sub h)) (s.ne _ (u.sub h))) (u.small x h).1

theorem zero (hx : x ∈ J.support) (h : x ∈ u.high.V) : u.log x = 0 := by
  rw [log,Function.comp_apply,Pi.div_apply,same_value s u.high hx (u.sub h) h,
    div_self (s.ne _ (u.sub h)),Complex.log_one]

theorem exp (h : x ∈ u.high.V) : Complex.exp (u.log x) = u.high.f x / s.f x :=
  Complex.exp_log (div_ne_zero (u.high.ne _ h) (s.ne _ (u.sub h)))

end Correction
end Transition
end FormalPrinciple
end
end ANNS.ChapterIV.JetTopology
