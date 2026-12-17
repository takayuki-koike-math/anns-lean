module

public import ANNS.ChapterIII.PolydiscLimits
public import Mathlib.Analysis.Complex.Liouville

/-! # ANNS III.1, pp.362–364. Composition, identity, local maximum principle and Liouville -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 570000

namespace ANNS.ChapterIII.Polydisc

open Complex
open scoped ComplexConjugate Classical

open Matrix ComplexTangent
open scoped Matrix ComplexOrder

open OneOne Wirtinger Asymptotics Filter Set Metric
open scoped Topology ContDiff

variable {n : ℕ} {f g : H n → ℂ} {x : H n}

variable {c z : H n} {R : Fin n → ℝ} {D : Set (H n)} {a : Fin n → ℕ}

theorem compose {m k : ℕ} {F : H n → H m} {G : H m → H k} {V : Set (H m)}
    (hF : DifferentiableOn ℂ F D) (hG : DifferentiableOn ℂ G V) (h : MapsTo F D V) :
    DifferentiableOn ℂ (G ∘ F) D := hG.comp hF h

theorem identity (hD : IsOpen D) (hc : IsPreconnected D)
    (hf : DifferentiableOn ℂ f D) (hg : DifferentiableOn ℂ g D)
    {V : Set (H n)} (hv : IsOpen V) (hne : V.Nonempty) (hs : V ⊆ D) (h : EqOn f g V) :
    EqOn f g D := by
  obtain ⟨z,hz⟩ := hne
  exact (Oka.Cauchy.analyticOnNhd_of_differentiableOn hD hf).eqOn_of_preconnected_of_eventuallyEq
    (Oka.Cauchy.analyticOnNhd_of_differentiableOn hD hg) hc (hs hz)
      (h.eventuallyEq_of_mem (hv.mem_nhds hz))

theorem maximum (hD : IsOpen D) (hc : IsPreconnected D) (hf : DifferentiableOn ℂ f D)
    (hx : x ∈ D) (h : IsLocalMax (norm ∘ f) x) : EqOn f (fun _ ↦ f x) D := by
  have hd : ∀ᶠ z in 𝓝 x, DifferentiableAt ℂ f z :=
    (hD.eventually_mem hx).mono fun y hy ↦ hf.differentiableAt (hD.mem_nhds hy)
  exact (Oka.Cauchy.analyticOnNhd_of_differentiableOn hD hf).eqOn_of_preconnected_of_eventuallyEq
    (fun _ _ ↦ analyticAt_const) hc hx (Complex.eventually_eq_of_isLocalMax_norm hd h)

theorem liouville (hf : Differentiable ℂ f) (hb : Bornology.IsBounded (range f)) :
    ∃ a, ∀ z, f z = a := hf.exists_const_forall_eq_of_bounded hb

end ANNS.ChapterIII.Polydisc
