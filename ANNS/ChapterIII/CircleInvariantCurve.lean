module

public import ANNS.ChapterIII.CircleRadial

/-! # Real analytic invariant Jordan curves, ANNS (248)

The hypothesis on the conjugacy is precisely the analytic conclusion used
in the paragraph after Remark III.3.6. This does not assert the general
Herman or Yoccoz theorem producing that conjugacy.
-/

@[expose] public section

open Filter Function Topology Set

namespace ANNS.ChapterIII.Dynamics.Collar

noncomputable section

/-- The parametrization of (248). -/
def curve (H : ℂ → ℂ) (s : ℝ) (z : Circle) : ℂ := H ((s:ℂ)*z)

/-- A regular real analytic Jordan curve, with holomorphic parametrization
near the unit circle, on the exterior side and invariant under G. -/
structure ExteriorCurve (G H : ℂ → ℂ) (s : ℝ) : Prop where
  radius : 1 < s
  continuous : Continuous (curve H s)
  injective : Injective (curve H s)
  analytic : ∀ z : Circle, AnalyticAt ℂ (fun w : ℂ => H ((s:ℂ)*w)) z
  regular : ∀ z : Circle, deriv (fun w : ℂ => H ((s:ℂ)*w)) (z:ℂ) ≠ 0
  exterior : ∀ z : Circle, 1 < ‖curve H s z‖
  hol : ∀ z : Circle, AnalyticAt ℂ G (curve H s z)
  invariant : G '' Set.range (curve H s) = Set.range (curve H s)

variable {g η : Circle ≃ₜ Circle} {hη : PreservesUnitOrientation η} {G H : ℂ → ℂ}

theorem curves_of_extensions (ha : RealAnalytic η hη)
    (hG : Extends g G) (hH : Univalent η H) (u : Circle)
    (he : ∀ z : Circle, g (η z) = η (u*z)) :
    ∀ᶠ s : ℝ in 𝓝[>] (1:ℝ), ExteriorCurve G H s ∧
      ∀ z : Circle, G (curve H s z) = curve H s (u*z) := by
  obtain ⟨U,hU,hz,hhol,hinj⟩ := hH.neighborhood
  have hu : ∀ᶠ s : ℝ in 𝓝 (1:ℝ), ∀ z : Circle, (s:ℂ)*z ∈ U :=
    uniform_circle (P := (· ∈ U)) fun z => hU.mem_nhds (hz z)
  have hd : ∀ᶠ s : ℝ in 𝓝 (1:ℝ), ∀ z : Circle, deriv H ((s:ℂ)*z) ≠ 0 := by
    apply uniform_circle (P := fun w => deriv H w ≠ 0)
    intro z
    have hn : deriv H (z:ℂ) ≠ 0 := by
      intro h
      have hp := radial_derivative ha hH.toExtends z
      simp [h] at hp
    exact (hH.hol z).deriv.continuousAt.eventually_ne hn
  have hc : ∀ᶠ s : ℝ in 𝓝 (1:ℝ), ∀ z : Circle,
      G (H ((s:ℂ)*z)) = H ((u:ℂ) * ((s:ℂ)*z)) :=
    uniform_circle (P := fun w => G (H w) = H ((u:ℂ)*w))
      (hG.conjugate hH.toExtends u he)
  have hg : ∀ᶠ s : ℝ in 𝓝 (1:ℝ), ∀ z : Circle,
      AnalyticAt ℂ G (H ((s:ℂ)*z)) := by
    apply uniform_circle (P := fun w => AnalyticAt ℂ G (H w))
    intro z
    have hgz : AnalyticAt ℂ G (H z) := by rw [hH.agrees]; exact hG.hol _
    exact (hH.hol z).continuousAt.eventually hgz.eventually_analyticAt
  filter_upwards [self_mem_nhdsWithin,hu.filter_mono nhdsWithin_le_nhds,
    hd.filter_mono nhdsWithin_le_nhds,hc.filter_mono nhdsWithin_le_nhds,
    hg.filter_mono nhdsWithin_le_nhds,exterior ha hH.toExtends] with s hs hsU hsd hsc hsg hse
  have hs0 : (s:ℂ) ≠ 0 := by
    have hs' : 1 < s := hs
    exact_mod_cast (show s ≠ 0 by linarith)
  have hconj (z : Circle) : G (curve H s z) = curve H s (u*z) := by
    unfold curve
    rw [hsc]
    change H ((u:ℂ) * ((s:ℂ)*z)) = H ((s:ℂ) * ((u:ℂ)*z))
    ring_nf
  refine ⟨⟨hs,?_,?_,?_,?_,hse,hsg,?_⟩,hconj⟩
  · apply continuous_iff_continuousAt.mpr
    intro z
    exact (hhol _ (hsU z)).continuousAt.comp (f := fun w : Circle => (s:ℂ)*w)
      (continuous_const.mul (show Continuous (fun w : Circle => (w:ℂ)) from
        continuous_subtypeVal)).continuousAt
  · intro z w heq
    exact Subtype.ext (mul_left_cancel₀ hs0 (hinj (hsU z) (hsU w) heq))
  · intro z
    exact (hhol _ (hsU z)).comp (f := fun w : ℂ => (s:ℂ)*w)
      (analyticAt_const.mul analyticAt_id)
  · intro z
    have hm : HasDerivAt (fun w : ℂ => (s:ℂ)*w) (s:ℂ) (z:ℂ) := by
      simpa using (hasDerivAt_id (z:ℂ)).const_mul (s:ℂ)
    have hv : HasDerivAt (fun w : ℂ => H ((s:ℂ)*w)) (deriv H ((s:ℂ)*z)*s) (z:ℂ) :=
      (hhol _ (hsU z)).differentiableAt.hasDerivAt.comp (z:ℂ) hm
    rw [hv.deriv]
    exact mul_ne_zero (hsd z) hs0
  · ext v
    constructor
    · rintro ⟨_,⟨z,rfl⟩,rfl⟩
      exact ⟨u*z,(hconj z).symm⟩
    · rintro ⟨z,rfl⟩
      exact ⟨curve H s (u⁻¹*z),⟨u⁻¹*z,rfl⟩,by rw [hconj,mul_inv_cancel_left]⟩

/-- ANNS (248), assuming the real analytic conjugacy in the preceding
theorem. Neither complex extensions nor a choice of their common domain
are required as inputs. -/
theorem formula_248 {hg : PreservesUnitOrientation g}
    (ha : RealAnalytic g hg) (hb : RealAnalytic η hη) (θ : ℝ)
    (he : ∀ z : Circle, g (η z) = η (Circle.exp (2*Real.pi*θ)*z)) :
    ∃ G H : ℂ → ℂ, Univalent g G ∧ Univalent η H ∧
      ∀ᶠ s : ℝ in 𝓝[>] (1:ℝ), ExteriorCurve G H s ∧
        ∀ z : Circle, G (curve H s z) = curve H s (Circle.exp (2*Real.pi*θ)*z) := by
  obtain ⟨G,hG⟩ := ha.univalent_extension
  obtain ⟨H,hH⟩ := hb.univalent_extension
  exact ⟨G,H,hG,hH,curves_of_extensions hb hG.toExtends hH _ he⟩

end
end ANNS.ChapterIII.Dynamics.Collar
