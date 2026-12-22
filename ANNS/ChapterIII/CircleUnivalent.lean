module

public import ANNS.ChapterIII.CircleGlue

/-! # Extending analytic circle conjugacies to neighborhoods -/

@[expose] public section

open Function Filter Topology Set

namespace ANNS.ChapterIII.Dynamics.Collar

noncomputable section

theorem Extends.comp {g h : Circle → Circle} {G H : ℂ → ℂ}
    (hg : Extends g G) (hh : Extends h H) :
    Extends (g ∘ h) (G ∘ H) :=
  ⟨fun z => (hg.hol (h z)).comp_of_eq (hh.hol z) (hh.agrees z),
    fun z => by rw [comp_apply,hh.agrees,hg.agrees,comp_apply]⟩

theorem Extends.unique {g : Circle → Circle} {G H : ℂ → ℂ}
    (hg : Extends g G) (hh : Extends g H) (z : Circle) :
    G =ᶠ[𝓝 (z:ℂ)] H :=
  germ_eq (z := z) (hg.hol z) (hh.hol z)
    (Eventually.of_forall fun w => (hg.agrees w).trans (hh.agrees w).symm)

theorem Extends.inverse {g : Circle ≃ₜ Circle} {G H : ℂ → ℂ}
    (hg : Extends g G) (hh : Extends g.symm H) (z : Circle) :
    ∀ᶠ w in 𝓝 (z:ℂ), H (G w) = w :=
  (hh.comp hg).unique (H := id)
    ⟨fun _ => analyticAt_id, fun w => by simp⟩ z

theorem Extends.conjugate {g h : Circle → Circle} {G H : ℂ → ℂ}
    (hg : Extends g G) (hh : Extends h H) (u₀ : Circle)
    (he : ∀ z : Circle, g (h z) = h (u₀*z)) (z : Circle) :
    ∀ᶠ w in 𝓝 (z:ℂ), G (H w) = H (u₀ * w) := by
  have hr : Extends (fun z => u₀*z) (fun w => (u₀:ℂ) * w) :=
    ⟨fun _ => analyticAt_const.mul analyticAt_id, fun _ => rfl⟩
  have h' : Extends (g ∘ h) (H ∘ fun w => (u₀:ℂ) * w) := by
    rw [show (g ∘ h) = h ∘ (fun z => u₀*z) from funext he]
    exact hh.comp hr
  exact (hg.comp hh).unique h' z

/-- A univalent extension includes its analytic inverse on a neighborhood of
the circle. The neighborhoods may be shrunk once more for compositions. -/
structure Univalent (g : Circle ≃ₜ Circle) (G : ℂ → ℂ) : Prop extends Extends g G where
  neighborhood : ∃ U : Set ℂ, IsOpen U ∧ (∀ z : Circle, (z:ℂ) ∈ U) ∧
    AnalyticOnNhd ℂ G U ∧ InjOn G U
  inverse : ∃ K : ℂ → ℂ, Extends g.symm K ∧
    (∀ z : Circle, ∀ᶠ w in 𝓝 (z:ℂ), K (G w) = w ∧ G (K w) = w)

theorem univalent {g : Circle ≃ₜ Circle} {G H : ℂ → ℂ}
    (hg : Extends g G) (hh : Extends g.symm H) : Univalent g G := by
  have hu (z : Circle) : ∀ᶠ w in 𝓝 (z:ℂ), H (G w) = w ∧ G (H w) = w :=
    (hg.inverse hh z).and ((Extends.inverse (g := g.symm) hh hg z))
  refine ⟨hg,?_,⟨H, hh,hu⟩⟩
  let U := interior {w : ℂ | AnalyticAt ℂ G w ∧ H (G w) = w}
  refine ⟨U,isOpen_interior,?_,?_,?_⟩
  · intro z
    exact mem_interior_iff_mem_nhds.mpr ((hg.hol z).eventually_analyticAt.and
      (hg.inverse hh z))
  · intro w hw
    have he : AnalyticAt ℂ G w ∧ H (G w) = w := interior_subset hw
    exact he.1
  · intro u hu v hv he
    have h₁ : AnalyticAt ℂ G u ∧ H (G u) = u := interior_subset hu
    have h₂ : AnalyticAt ℂ G v ∧ H (G v) = v := interior_subset hv
    exact h₁.2.symm.trans ((congrArg H he).trans h₂.2)

def RealAnalytic (g : Circle ≃ₜ Circle) (hg : PreservesUnitOrientation g) : Prop :=
  (∀ t, AnalyticAt ℝ (unitOrientationLift hg : CircleDeg1Lift) t) ∧
    (∀ t, AnalyticAt ℝ (↑(unitOrientationLift hg)⁻¹ : CircleDeg1Lift) t)

theorem RealAnalytic.univalent_extension {g : Circle ≃ₜ Circle}
    {hg : PreservesUnitOrientation g} (ha : RealAnalytic g hg) :
    ∃ G : ℂ → ℂ, Univalent g G := by
  obtain ⟨G,hG⟩ := extend ha.1 (unitOrientationLift_projection hg)
  have hi (t : ℝ) : Circle.exp (2 * Real.pi * (↑(unitOrientationLift hg)⁻¹ : CircleDeg1Lift) t) =
      g.symm (Circle.exp (2 * Real.pi * t)) := by
    apply g.injective
    rw [g.apply_symm_apply, ← unitOrientationLift_projection hg]
    change Circle.exp (2 * Real.pi * (↑(unitOrientationLift hg) * ↑(unitOrientationLift hg)⁻¹ :
      CircleDeg1Lift) t) = _
    simp
  obtain ⟨H,hH⟩ := extend ha.2 hi
  exact ⟨G,univalent hG hH⟩

end
end ANNS.ChapterIII.Dynamics.Collar
