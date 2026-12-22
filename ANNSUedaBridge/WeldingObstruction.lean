module

public import ANNSUedaBridge.WeldingSide

/-! # ANNS III.3.11. The welding of the maximal disk cannot be analytic. -/

@[expose] public section
open Set Function TopologicalSpace Filter Metric
open scoped Topology Classical
open ANNS.ChapterIV.Suspension
namespace ANNS.ChapterIII.Dynamics
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1760000
set_option synthInstance.maxHeartbeats 270000
set_option Elab.async false

namespace Welding
variable {f g h k u v : ℂ → ℂ} {x y z d e μ : ℂ} {r : ℝ} {U V : Set ℂ}

/-- Analytic trace on the unit circle, expressed through a holomorphic extension. -/
def TraceAnalytic (k : ℂ → ℂ) : Prop :=
  ∃ K : ℂ → ℂ, AnalyticOnNhd ℂ K rim ∧ EqOn K k rim

theorem Outer.trace (q : Outer f) (h : MapsTo f rim rim) : TraceAnalytic f := by
  obtain ⟨G,hG,e⟩ := reflection q h
  exact ⟨G,hG,e.mono rim_out⟩

theorem TraceAnalytic.congr (t : TraceAnalytic f) (v : EqOn f g rim) :
    TraceAnalytic g := by
  obtain ⟨A,h,e⟩ := t
  exact ⟨A,h,e.trans v⟩

theorem TraceAnalytic.comp (u : TraceAnalytic f) (v : TraceAnalytic g)
    (t : MapsTo g rim rim) : TraceAnalytic (f ∘ g) := by
  obtain ⟨F,l,e⟩ := u
  obtain ⟨G,r,q⟩ := v
  exact ⟨F ∘ G,fun x hx => (l (G x) (by rw [q hx];exact t hx)).comp (r x hx),
    fun x hx => by simp only [comp_apply,q hx,e (t hx)]⟩

/-- An interior chart of maximal normalized radius cannot be welded
analytically to an exterior conformal chart by an orientation-preserving
boundary parametrization. -/
theorem Maximal.nonanalytic (h : Maximal f) (p : DifferentiableOn ℂ f inside)
    (q : Outer g) (t : MapsTo k rim rim) (s : Positive k)
    (e : EqOn f (g ∘ k) rim) : ¬ TraceAnalytic k := by
  rintro ⟨K,a,v⟩
  have b : MapsTo K rim rim := fun z hz => by rw [v hz]; exact t hz
  have c := (s.congr v.symm).outward b a
  exact h.no_outer_match p q a b c (fun z hz => by rw [e hz,comp_apply,comp_apply,v hz])

end Welding
end
end ANNS.ChapterIII.Dynamics
