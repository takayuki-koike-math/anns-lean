module

public import ANNS.ChapterIII.UniformDirMass

/-! # ANNS III.2.176. The zero integral cannot accommodate two sheets of positive mass. -/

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


variable [T2Space X]

theorem compare (S T : Sheet D.b p P.map) (hd : Disjoint S.s T.s)
    (he : Disjoint E.B.s (S.s ∪ T.s)) (hr : ‖Q.z‖ + Q.r < E.R)
    (ha : ∀ x ∈ S.s ∪ T.s,H.v =ᶠ[𝓝 x] fun y => P.correction y + H.a) (x : X) :
    P.contribution E.B (Q.tail E.R (H.offset Q)) x +
    P.contribution S Q.q x + P.contribution T Q.q x ≤
      H.mass Q x + ‖D.grad (H.v - P.correction) x‖^2 := by
  unfold contribution
  by_cases hx : x ∈ E.B.s
  · have h₁ : x ∉ S.s := fun h => disjoint_left.mp he hx (.inl h)
    have h₂ : x ∉ T.s := fun h => disjoint_left.mp he hx (.inr h)
    rw [indicator_of_mem hx,indicator_of_notMem h₁,indicator_of_notMem h₂,add_zero,add_zero,
      H.exterior_mass Q hr hx]
    exact le_add_of_nonneg_right (sq_nonneg _)
  rw [indicator_of_notMem hx,zero_add]
  by_cases h₁ : x ∈ S.s
  · have hn : x ≠ p := fun e => S.finite (mem_of_eq_of_mem e.symm h₁)
    rw [indicator_of_mem h₁,indicator_of_notMem (disjoint_left.mp hd h₁),add_zero,
      H.exact_mass Q hn hx (ha x (.inl h₁))]
    exact le_add_of_nonneg_right (sq_nonneg _)
  rw [indicator_of_notMem h₁,zero_add]
  by_cases h₂ : x ∈ T.s
  · have hn : x ≠ p := fun e => T.finite (mem_of_eq_of_mem e.symm h₂)
    rw [indicator_of_mem h₂,H.exact_mass Q hn hx (ha x (.inr h₂))]
    exact le_add_of_nonneg_right (sq_nonneg _)
  rw [indicator_of_notMem h₂]
  exact H.lower Q hx

theorem lower_energy (S T : Sheet D.b p P.map) (hd : Disjoint S.s T.s)
    (he : Disjoint E.B.s (S.s ∪ T.s)) (hr : ‖Q.z‖ + Q.r < E.R)
    (ha : ∀ x ∈ S.s ∪ T.s,H.v =ᶠ[𝓝 x] fun y => P.correction y + H.a)
    (hc : closedBall Q.z Q.r ⊆ P.map '' S.s ∩ P.map '' T.s) :
    (∫ z, Q.q z) ≤ D.total (H.v - P.correction) := by
  let C := H.offset Q
  have h₀ := (Q.support_tail E.R C).trans E.cover
  have h₁ := Q.supp.trans (hc.trans inter_subset_left)
  have h₂ := Q.supp.trans (hc.trans inter_subset_right)
  have hm := Q.smooth.continuous.measurable
  have ht := (Q.continuous_tail E.R C).measurable
  have i₀ := P.integrable_sheet E.B ht h₀
    (by rw [Q.integral_tail]; exact neg_ne_zero.mpr Q.positive.ne')
  have i₁ := P.integrable_sheet S hm h₁ Q.positive.ne'
  have i₂ := P.integrable_sheet T hm h₂ Q.positive.ne'
  have hu := (Controlled.test_energy H.test).sub P.correction_energy
  have hi := (memLp_two_iff_integrable_sq_norm hu.mem.aestronglyMeasurable).mp hu.mem
  obtain ⟨hi',hz⟩ := H.zero_integral Q
  have hl := integral_mono ((i₀.add i₁).add i₂) (hi'.add hi) (H.compare Q S T hd he hr ha)
  rw [integral_add' (i₀.add i₁) i₂,integral_add' i₀ i₁,integral_add' hi' hi,
    P.integral_sheet E.B ht h₀,P.integral_sheet S hm h₁,P.integral_sheet T hm h₂,
    Q.integral_tail,neg_add_cancel,hz,zero_add,zero_add] at hl
  exact hl

end Fitting

end Dipole

end Surface

end ANNS.ChapterIII.Uniformization
