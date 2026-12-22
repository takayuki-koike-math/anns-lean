module

public import ANNS.ChapterIII.CircleExternalConjugacy
public import ANNS.ChapterIII.CircleExteriorTrace
public import ANNS.ChapterIII.CircleErgodic
public import ANNS.ChapterIII.PerezBoundaryOrbit

/-! # From the external rotation number to boundary dynamics

This combines III.3.4 with the collar estimates of III.3.21. The external
extensions, rotation number, boundary values and full support are separate
inputs. In particular no ergodicity assumption is made here.
-/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology

namespace ANNS.ChapterIII.Dynamics.Perez

variable {K : Set ℂ} {h f : OpenPartialHomeomorph ℂ ℂ}
    {p : Circle → frontier K} {G H : ℂ → ℂ} {g : Circle ≃ₜ Circle} {r θ : ℝ}

/-- A holomorphic extension of the conjugated map, invertible along the
circle, induces the positive orientation. This follows from the exterior
side of the annulus and needs no boundary regularity for the compactum. -/
theorem exterior_positive (hh : Exterior K h) (hk : IsCompact K) (hn : K.Nonempty)
    (hs : K ⊆ f.source) (hi : f '' K = K)
    (hG : Collar.Extends g G) (hH : Collar.Extends g.symm H)
    (hr : 1 < r) (hext : ∀ z : ℂ, 1 < ‖z‖ → ‖z‖ < r → G z = h.symm (f (h z))) :
    PreservesUnitOrientation g := by
  obtain ⟨b,hb,hb'⟩ := hh.lemma_3_21_iii hk hn hs hi zero_lt_one
  have side (y : Circle) : ∀ᶠ s : ℝ in 𝓝[>] (1 : ℝ), 1 ≤ ‖G ((s:ℂ)*y)‖ := by
    filter_upwards [self_mem_nhdsWithin,
      eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds (lt_min hr hb))]
      with s hs ht
    change 1 < s at hs
    have he : ‖(s:ℂ)*y‖ = s := by
      rw [norm_mul,Circle.norm_coe,mul_one,Complex.norm_real,Real.norm_eq_abs,
        abs_of_pos (zero_lt_one.trans hs)]
    have ha : 1 < ‖(s:ℂ)*y‖ := by rw [he]; exact hs
    have hc : ‖(s:ℂ)*y‖ < min r b := by rw [he]; exact ht
    rw [hext _ ha (lt_min_iff.mp hc).1]
    exact (hb' _ ha (lt_min_iff.mp hc).2).2.2.2.1.le
  obtain ⟨hg,_⟩ := Collar.exterior_trace hG hH side
  exact hg

/-- ANNS III.3.20. The exterior map h is given. No fixed point or
continuous extension of h to the finite boundary is required. -/
theorem lemma_3_20 (hh : ExteriorHolomorphic K h) (hk : IsCompact K)
    (hn : K.Nonempty) (hs : K ⊆ f.source) (hi : f '' K = K)
    (hf : AnalyticOnNhd ℂ f K) (hf' : AnalyticOnNhd ℂ f.symm K) :
    ∃ (g : Circle ≃ₜ Circle) (G H : ℂ → ℂ) (r : ℝ) (hg : PreservesUnitOrientation g),
      1 < r ∧ Collar.RealAnalytic g hg ∧
      Collar.Extends g G ∧ Collar.Extends g.symm H ∧
      (∀ z : ℂ, 1 < ‖z‖ → ‖z‖ < r → G z = h.symm (f (h z))) ∧
      (∀ z : ℂ, 1 < ‖z‖ → ‖z‖ < r → H z = h.symm (f.symm (h z))) ∧
      (∀ z : Circle, ∀ᶠ w in 𝓝 (z:ℂ), H (G w) = w) ∧
      (∀ z : Circle, ∀ᶠ w in 𝓝 (z:ℂ), G (H w) = w) := by
  obtain ⟨g,G,H,s,h₁,hG,hH,eqG,eqH⟩ := hh.extend_both hk hn hs hi hf hf'
  have hg := exterior_positive hh.toExterior hk hn hs hi hG hH h₁ eqG
  exact ⟨g,G,H,s,hg,h₁,Collar.analytic_of_extensions hG hH hg,hG,hH,eqG,eqH,
    hG.inverse hH,Collar.Extends.inverse (g := g.symm) hH hG⟩

theorem external_orientation (hh : Exterior K h) (hk : SiegelCompactum f K)
    (hG : Collar.Extends g G) (hH : Collar.Extends g.symm H)
    (hr : 1 < r) (hext : ∀ z : ℂ, 1 < ‖z‖ → ‖z‖ < r → G z = h.symm (f (h z))) :
    PreservesUnitOrientation g :=
  exterior_positive hh hk.compact hk.connected.nonempty hk.branches.source hk.invariant hG hH hr hext

/-- For a given extension and (266), the hypotheses of III.3.4 follow
from complex analyticity. Both lifts come from the same circle map. -/
theorem external_ergodic (hG : Collar.Extends g G) (hH : Collar.Extends g.symm H)
    (hg : PreservesUnitOrientation g) (hi : Irrational θ)
    (rot : unitRotationNumber hg = (θ : AddCircle (1:ℝ))) :
    QuasiErgodic g normalizedLength ∧
      QuasiMeasurePreserving g.symm normalizedLength normalizedLength := by
  obtain ⟨ha,hb⟩ := Collar.analytic_of_extensions hG hH hg
  exact theorem_3_4 hg (contDiff_iff_contDiffAt.mpr fun x => (ha x).contDiffAt)
    (contDiff_iff_contDiffAt.mpr fun x => (hb x).contDiffAt) hi rot

/-- Conditional form of III.3.30, on the actual frontier of the invariant set. -/
theorem dense_orbits_of_external_rotation
    [Measure.IsOpenPosMeasure (harmonicMeasure normalizedLength p)]
    (hh : Exterior K h) (hk : SiegelCompactum f K)
    (hG : Collar.Extends g G) (hH : Collar.Extends g.symm H)
    (hr : 1 < r) (hext : ∀ z : ℂ, 1 < ‖z‖ → ‖z‖ < r → G z = h.symm (f (h z)))
    (hi : Irrational θ)
    (rot : unitRotationNumber (external_orientation hh hk hG hH hr hext) =
      (θ : AddCircle (1:ℝ)))
    (hp : BoundaryValues h normalizedLength p) :
    Dense (denseOrbits hk.boundary) ∧ IsGδ (denseOrbits hk.boundary) ∧
      harmonicMeasure normalizedLength p (denseOrbits hk.boundary) = 1 := by
  let _ := normalizedLength_probability
  exact dense_orbits_from_extension hh hk hp
    (external_ergodic hG hH (external_orientation hh hk hG hH hr hext) hi rot).1 hG.hol hH.hol hG.agrees hH.agrees
    (hG.inverse hH) hr hext

end ANNS.ChapterIII.Dynamics.Perez
