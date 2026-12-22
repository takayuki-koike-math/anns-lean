module

public import ANNSUedaBridge.WeldingCollar

/-! # ANNS III.3.11. Exterior transport and Schwarz reflection without prescribing an inverse. -/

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

open ANNS.ChapterIII.SmallCycles

open scoped ContDiff
variable {l m n : ℂ → ℂ}

open scoped ComplexConjugate
variable {a b : ℂ}

variable {R δ ε B t : ℝ} {pole : ℝ → ℂ}

variable {P F G : ℂ → ℂ}

theorem Outer.continuous (q : Outer F) (hx : x ∈ rim) : ContinuousWithinAt F outside x :=
  ((q _ hx).self_of_nhds (rim_out hx)).continuousWithinAt

theorem Collar.pull (p : Collar f g) (q : Outer F) (h : MapsTo F rim (g '' rim))
    (m : ∀ x ∈ rim, ∀ᶠ z in 𝓝[outside] x, F z ∉ domain f) : Outer (backChart g ∘ F) := by
  intro x hx
  obtain ⟨y,hy,e⟩ := h hx
  have u : Tendsto F (𝓝[outside] x) (𝓝[(domain f)ᶜ] (F x)) :=
    tendsto_nhdsWithin_iff.mpr ⟨q.continuous hx,m x hx⟩
  have b : ∀ᶠ z in 𝓝[outside] x, F z ∈ strip g :=
    u (show strip g ∈ 𝓝[(domain f)ᶜ] (F x) by rw [← e];exact p.covers y hy)
  have v : Tendsto F (𝓝[outside] x) (𝓝[strip g] (F x)) :=
    tendsto_nhdsWithin_iff.mpr ⟨q.continuous hx,b⟩
  have i : F x ∈ strip g := ⟨_,rim_belt hy,e⟩
  have j : backChart g (F x) ∈ rim := by rw [← e,p.left (rim_belt hy)];exact hy
  have z := ((p.cont _ i).tendsto.comp v).eventually (near_two j)
  filter_upwards [q x hx,(eventually_nhdsWithin_iff.mp b).eventually_nhds,
    eventually_nhdsWithin_iff.mp z] with w a t r l
  exact within_comp (p.inverse_regular (t.self_of_nhds l) (r l))
    (a l) (eventually_nhdsWithin_iff.mpr t)

theorem Collar.trace (p : Collar f g) (q : Outer F) (h : MapsTo F rim (g '' rim))
    (m : ∀ x ∈ rim, ∀ᶠ z in 𝓝[outside] x, F z ∉ domain f) :
    TraceAnalytic (backChart g ∘ F) := by
  apply (p.pull q h m).trace
  intro x hx
  obtain ⟨y,hy,e⟩ := h hx
  rwa [comp_apply,← e,p.left (rim_belt hy)]

end Welding
end
end ANNS.ChapterIII.Dynamics
