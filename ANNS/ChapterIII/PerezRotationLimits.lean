module

public import ANNS.ChapterIII.PerezBoundaryDynamics
public import ANNS.ChapterIII.PerezSupport
public import ANNS.ChapterIII.CircleRotationHomeomorph

/-! # Exterior harmonic measure and rotation limits in ANNS III.3.29–30

The two limits in (265) and (266) have different roles. Here the
circle maps and their uniform convergence are hypotheses. Constructing
those approximations from the analytic data is a separate problem.
-/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology

namespace ANNS.ChapterIII.Dynamics.Perez

variable {K : Set ℂ} {h f : OpenPartialHomeomorph ℂ ℂ}
    {p : Circle → frontier K} {θ : ℝ} {g : Circle ≃ₜ Circle}

/-- Definition III.3.29 and the support assertion following it. -/
theorem harmonic_measure_full (hh : ExteriorHolomorphic K h)
    (hk : IsCompact K) (hn : K.Nonempty) :
    ∃ p : Circle → frontier K, BoundaryValues h normalizedLength p ∧
      IsProbabilityMeasure (harmonicMeasure normalizedLength p) ∧
      Measure.IsOpenPosMeasure (harmonicMeasure normalizedLength p) ∧
      (∀ B : Set (frontier K), MeasurableSet B →
        harmonicMeasure normalizedLength p B = normalizedLength (p ⁻¹' B)) ∧
      ∀ q : Circle → frontier K, BoundaryValues h normalizedLength q →
        harmonicMeasure normalizedLength p = harmonicMeasure normalizedLength q := by
  obtain ⟨q,hq,ha,hb,hc⟩ := harmonic_measure_normalized hh hk hn
  exact ⟨q,hq,ha,harmonic_full_support (normalizedLength_projection (-(1:ℝ)/2))
    hh hk hq,hb,hc⟩

/-- A uniform limit of positive circle maps conjugate to the same
rotation. The conjugacies need not converge. -/
theorem rotation_of_conjugate_limit (hg : PreservesUnitOrientation g)
    {G : ℕ → Circle ≃ₜ Circle} (pos : ∀ n, PreservesUnitOrientation (G n))
    (lim : TendstoUniformly (fun n => (G n : Circle → Circle)) g atTop)
    (conj : ∀ n, ∃ u : Circle ≃ₜ Circle, PreservesUnitOrientation u ∧
      ∀ z, u (Circle.exp (2 * Real.pi * θ) * z) = G n (u z)) :
    unitRotationNumber hg = (θ : AddCircle (1 : ℝ)) := by
  obtain ⟨k,hk,act,rot⟩ := lemma_3_2_unit_rigid θ
  have eq (n : ℕ) : unitRotationNumber (pos n) = (θ : AddCircle (1 : ℝ)) := by
    obtain ⟨u,hu,e⟩ := conj n
    have he : Function.Semiconj u k (G n) := by
      intro z
      rw [act]
      exact e z
    exact (lemma_3_2_unit_conjugacy hk (pos n) hu he).trans rot
  apply tendsto_nhds_unique (lemma_3_2_unit_continuity hg pos lim)
  exact tendsto_const_nhds.congr' (Eventually.of_forall fun n => (eq n).symm)

/-- Two successive applications of III.3.2, first for a fixed angle in
(265), then for varying angles in (266). No common rate is needed. -/
theorem rotation_of_two_limits (hg : PreservesUnitOrientation g)
    {β : ℕ → ℝ} (hb : Tendsto β atTop (𝓝 θ))
    {B : ℕ → Circle ≃ₜ Circle} (pos : ∀ j, PreservesUnitOrientation (B j))
    (lim : TendstoUniformly (fun j => (B j : Circle → Circle)) g atTop)
    (inner : ∀ j, ∃ G : ℕ → Circle ≃ₜ Circle, (∀ n, PreservesUnitOrientation (G n)) ∧
      TendstoUniformly (fun n => (G n : Circle → Circle)) (B j) atTop ∧
      ∀ n, ∃ u : Circle ≃ₜ Circle, PreservesUnitOrientation u ∧
        ∀ z, u (Circle.exp (2 * Real.pi * β j) * z) = G n (u z)) :
    unitRotationNumber hg = (θ : AddCircle (1 : ℝ)) := by
  have eq (j : ℕ) : unitRotationNumber (pos j) = (β j : AddCircle (1 : ℝ)) := by
    obtain ⟨G,hG,hL,hC⟩ := inner j
    exact rotation_of_conjugate_limit (pos j) hG hL hC
  have ht : Tendsto (fun j => (β j : AddCircle (1 : ℝ))) atTop
      (𝓝 (θ : AddCircle (1 : ℝ))) :=
    ((AddCircle.continuous_mk' (1:ℝ)).tendsto θ).comp hb
  apply tendsto_nhds_unique (lemma_3_2_unit_continuity hg pos lim)
  exact ht.congr' (Eventually.of_forall fun j => (eq j).symm)

/-- III.3.30 for a given Siegel compactum and (266). This holds for
any representative of the radial boundary values. Neither full support
nor ergodicity is an input. -/
theorem dense_orbits_of_266 (hh : ExteriorHolomorphic K h)
    (hk : SiegelCompactum f K) (hi : Irrational θ)
    (rot : ∀ (g : Circle ≃ₜ Circle) (G : ℂ → ℂ) (r : ℝ) (hg : PreservesUnitOrientation g),
      1 < r → Collar.Extends g G →
      (∀ z : ℂ, 1 < ‖z‖ → ‖z‖ < r → G z = h.symm (f (h z))) →
      unitRotationNumber hg = (θ : AddCircle (1:ℝ)))
    (hp : BoundaryValues h normalizedLength p) :
    Dense (denseOrbits hk.boundary) ∧ IsGδ (denseOrbits hk.boundary) ∧
      harmonicMeasure normalizedLength p (denseOrbits hk.boundary) = 1 := by
  obtain ⟨g,G,H,r,hg,hr,_,hG,hH,hext,_⟩ := lemma_3_20 hh hk.compact hk.connected.nonempty
    hk.branches.source hk.invariant hk.branches.regular hk.branches.inverse
  let _ := harmonic_full_support (normalizedLength_projection (-(1:ℝ)/2)) hh hk.compact hp
  exact dense_orbits_of_external_rotation hh.toExterior hk hG hH hr hext hi
    (rot g G r hg hr hG hext) hp

end ANNS.ChapterIII.Dynamics.Perez
