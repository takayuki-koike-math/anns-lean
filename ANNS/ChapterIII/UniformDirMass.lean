module

public import ANNS.ChapterIII.UniformDirFittedTest
public import ANNS.ChapterIII.UniformDirMassAlgebra

/-! # ANNS III.2.176. Signed area on the exterior and the two ordinary sheets, and control elsewhere. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 230000
set_option maxRecDepth 5200

open Function Filter Set Metric
open scoped Topology Classical ComplexConjugate
namespace ANNS.ChapterIII.Uniformization

variable {z w a b : ℂ} {U V : Set ℂ} {f g : ℂ → ℂ} {r : ℝ}

open ComplexTangent ComplexGeometry ComplexGeometry.Atlas
open ComplexGeometry.TranslationCurve (chart good_chart_iff)
open ComplexGeometry.Tangent (disk diskAtlas)

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
  {A : Atlas X} {B : Atlas Y} {x i : X} {F : X → ℂ} {G : Y → X}

open MeasureTheory TopologicalSpace
open TranslationCurve (jac)
open Hypersurface (plane)
open scoped ENNReal ContDiff

namespace Surface

variable {p j : X} {S T : Set X} {D : Surface A}

variable {u v : X → ℝ} {W Z : X → ℂ} {h : ℝ → ℝ}

variable [MeasurableSpace X] [BorelSpace X] [SigmaCompactSpace X]


namespace Dipole

variable (P : Dipole D p)

open Pole Planar


namespace Fitting

variable {P : Dipole D p} {E : Exterior D.b p P.map}
  (H : Fitting P E) (Q : Probe)


open Complex

theorem chain (h : x ≠ p) :
    H.mass Q x =
      -(Q.φ (P.imag x) • (-I * D.grad P.real x) * conj (D.grad (H.testFunction Q) x)).im := by
  rw [mass,wedge,Surface.grad_real (P.imag_smooth h) (Q.dJ _),P.gradient_relation h]

theorem exterior_mass (hr : ‖Q.z‖ + Q.r < E.R) (h : x ∈ E.B.s) :
    H.mass Q x = Q.tail E.R (H.offset Q) (P.map x) * P.jac x := by
  have hn : x ≠ p := fun e => E.B.finite (mem_of_eq_of_mem e.symm h)
  have hz : Q.q (P.map x) = 0 := by
    by_contra he
    have h₁ := mem_closedBall.mp (Q.supp he)
    rw [dist_eq_norm] at h₁
    have hk : ‖P.map x‖ ≤ ‖P.map x - Q.z‖ + ‖Q.z‖ := by
      simpa using norm_add_le (P.map x - Q.z) Q.z
    linarith [E.outside x h]
  rw [H.chain Q hn,D.grad_congr (H.outer_eq Q h),
    grad_pullback (P.regular hn) (Q.first_smooth E.R (H.offset Q)).contDiffAt,
    wedge_pullback,Probe.tail,Pi.sub_apply,hz,sub_zero]
  rfl

variable [T2Space X]

theorem inner_grad (h : x ≠ p) (he : x ∉ E.B.s) :
    D.grad (H.testFunction Q) x = Q.ψ (H.model x) • D.grad H.model x := by
  rw [D.grad_congr (H.inner_eq Q h he),finite,
    Surface.grad_sub ((H.smooth h).comp Q.smooth_G.contDiffAt) (C.const D _),
    D.grad_const,sub_zero,Surface.grad_real (H.smooth h) (Q.dG _)]

theorem exact_mass (h : x ≠ p) (he : x ∉ E.B.s)
    (ha : H.v =ᶠ[𝓝 x] fun y => P.correction y + H.a) :
    H.mass Q x = Q.q (P.map x) * P.jac x := by
  have ht := H.exact_of ha
  rw [H.chain Q h,H.inner_grad Q h he,D.grad_congr ht,ht.eq_of_nhds,
    show Q.ψ (P.real x) • D.grad P.real x = (Q.ψ (P.real x) : ℂ) * D.grad P.real x from Complex.real_smul,wedge_pullback,Complex.ofReal_re,mul_comm (Q.φ _)]
  rfl

theorem lower (he : x ∉ E.B.s) : 0 ≤ H.mass Q x + ‖D.grad (H.v - P.correction) x‖^2 := by
  by_cases h : x = p
  · subst x
    rw [mass,D.wedge_out _ (notMem_tsupport_iff_eventuallyEq.mpr (H.at_pole Q)),
      neg_zero,zero_add]
    exact sq_nonneg _
  rw [H.chain Q h,H.inner_grad Q h he,H.difference h]
  exact wedge_lower _ _ _ _ (Q.weight _ _)

end Fitting

end Dipole

end Surface

end ANNS.ChapterIII.Uniformization
