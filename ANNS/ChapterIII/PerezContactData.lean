module

public import ANNS.ChapterIII.PerezQuadratic
public import ANNS.ChapterIII.PerezRotationDynamics

/-! # ANNS III.3.24. The parameter disc and the external rotation comparison (265). -/

@[expose] public section
noncomputable section
open Set Function Filter Metric
open scoped Topology

namespace ANNS.ChapterIII.Dynamics.Perez

/-- A normalized rotation domain before taking its closure. -/
structure ContactDisc (f : OpenPartialHomeomorph ℂ ℂ) (θ : ℝ) (U : Set ℂ)
    (φ : ℂ → ℂ) (R : ℝ) : Prop where
  pos : 0 < R
  zero : φ 0 = 0
  first : deriv φ 0 = 1
  hol : AnalyticOnNhd ℂ φ (ball 0 R)
  inj : InjOn φ (ball 0 R)
  maps : MapsTo φ (ball 0 R) U
  equation : ∀ w ∈ ball (0:ℂ) R, f (φ w) = φ (multiplier θ * w)

/-- The external rotation number of K for one choice of exterior chart. -/
def ExternalAngle (f : OpenPartialHomeomorph ℂ ℂ) (K : Set ℂ) (θ : ℝ) : Prop :=
  ∃ (h : OpenPartialHomeomorph ℂ ℂ) (g : Circle ≃ₜ Circle)
    (G H : ℂ → ℂ) (r : ℝ) (hg : PreservesUnitOrientation g),
    ExteriorHolomorphic K h ∧ 1 < r ∧ Collar.Extends g G ∧ Collar.Extends g.symm H ∧
    (∀ z : ℂ, 1 < ‖z‖ → ‖z‖ < r → G z = h.symm (f (h z))) ∧
    unitRotationNumber hg = (θ : AddCircle (1:ℝ))

/-- Local interface for (265). The filled compactum is already available. -/
def Comparison265 : Prop :=
  ∀ {f : OpenPartialHomeomorph ℂ ℂ} {θ : ℝ} {U : Set ℂ} {φ : ℂ → ℂ} {R : ℝ},
    Admissible f U → Irrational θ → deriv f 0 = multiplier θ →
    ContactDisc f θ U φ R →
    SiegelCompactum f (fill (closure (φ '' ball 0 R))) →
    ExternalAngle f (fill (closure (φ '' ball 0 R))) θ

end ANNS.ChapterIII.Dynamics.Perez
