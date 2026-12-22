module

public import ANNS.ChapterIII.CircleOrientation

/-!
# Rotation numbers for orientation-preserving homeomorphisms of U(1)

The input is a homeomorphism preserving the order of triples of points.
No real lift or choice of an argument for a conjugating map is an input.
-/

@[expose] public section

open Function Filter Topology

namespace ANNS.ChapterIII.Dynamics

noncomputable section

/-- Rotation number of a positive circle homeomorphism, in turns. -/
def unitRotationNumber {g : Circle ≃ₜ Circle} (hg : PreservesUnitOrientation g) :
    AddCircle (1 : ℝ) := rotationClass (unitOrientationLift hg)

/-- The natural lift obtained directly from the order of triples has all the
properties in the first sentence of ANNS Lemma III.3.2. -/
theorem lemma_3_2_exists_lift {g : Circle ≃ₜ Circle} (hg : PreservesUnitOrientation g) :
    ∃ G : ℝ ≃ₜ ℝ, StrictMono G ∧ G 0 ∈ Set.Ico (0 : ℝ) 1 ∧
      (∀ x : ℝ, G (x+1) = G x + 1) ∧
      ∀ x : ℝ, Circle.exp (2 * Real.pi * G x) = g (Circle.exp (2 * Real.pi * x)) := by
  let f := unitOrientationLift hg
  refine ⟨(CircleDeg1Lift.toOrderIso f).toHomeomorph, (CircleDeg1Lift.toOrderIso f).strictMono,
    ?_, (f : CircleDeg1Lift).map_add_one, unitOrientationLift_projection hg⟩
  change liftFormula (toTurns g) 0 ∈ Set.Ico (0 : ℝ) 1
  rw [liftFormula_zero]
  exact ⟨turn_nonneg _, turn_lt_one _⟩

/-- Compatibility with any continuous lift representing the prescribed map. -/
theorem unitRotationNumber_of_lift {g : Circle ≃ₜ Circle} (hg : PreservesUnitOrientation g)
    {f : CircleDeg1Lift} (hf : Continuous f) (h : unitCircleMap f = g) :
    unitRotationNumber hg = rotationClass f := by
  apply lemma_3_2_unitCircle_lift_independent (CircleDeg1Lift.toOrderIso
    (unitOrientationLift hg)).continuous hf
  rw [unitOrientationLift_projects, h]

theorem unitCircleMap_mul (f h : CircleDeg1Lift) :
    unitCircleMap (f * h) = unitCircleMap f ∘ unitCircleMap h := by
  funext z
  simp [unitCircleMap]

theorem unitCircleMap_inv_apply (f : CircleDeg1Liftˣ) (z : Circle) :
    unitCircleMap f (unitCircleMap (↑f⁻¹) z) = z := by
  change (unitCircleMap f ∘ unitCircleMap (↑f⁻¹)) z = z
  rw [← unitCircleMap_mul]
  simp [unitCircleMap]

/-- Conjugacy in U(1), with the conjugating homeomorphism given on U(1) alone. -/
theorem lemma_3_2_unit_conjugacy {g k h : Circle ≃ₜ Circle}
    (hg : PreservesUnitOrientation g) (hk : PreservesUnitOrientation k)
    (hh : PreservesUnitOrientation h) (hc : Semiconj h g k) :
    unitRotationNumber hk = unitRotationNumber hg := by
  let H := unitOrientationLift hh
  let F := unitOrientationLift hg
  have hp : unitCircleMap H = h := unitOrientationLift_projects hh
  have fp : unitCircleMap F = g := unitOrientationLift_projects hg
  have hFk : unitCircleMap (↑H * ↑F * ↑H⁻¹) = k := by
    rw [unitCircleMap_mul, unitCircleMap_mul]
    funext z
    simp only [comp_apply, fp, hp]
    rw [hc]
    have hz := unitCircleMap_inv_apply H z
    rw [hp] at hz
    rw [hz]
  rw [unitRotationNumber_of_lift hk (f := ↑H * ↑F * ↑H⁻¹)
    (CircleDeg1Lift.toOrderIso (H * F * H⁻¹)).continuous hFk]
  exact lemma_3_2_rotation_conjugacy H F

/-- Uniform convergence of positive U(1) homeomorphisms implies convergence
of their rotation numbers. -/
theorem lemma_3_2_unit_continuity {g : Circle ≃ₜ Circle} {G : ℕ → Circle ≃ₜ Circle}
    (hg : PreservesUnitOrientation g) (hG : ∀ j, PreservesUnitOrientation (G j))
    (h : TendstoUniformly (fun j => (G j : Circle → Circle)) g atTop) :
    Tendsto (fun j => unitRotationNumber (hG j)) atTop (𝓝 (unitRotationNumber hg)) := by
  apply lemma_3_2_unitCircle_continuity
    (fun j => (CircleDeg1Lift.toOrderIso (unitOrientationLift (hG j))).continuous)
    (CircleDeg1Lift.toOrderIso (unitOrientationLift hg)).continuous
  simpa only [unitOrientationLift_projects] using h

/-- The periodic-point criterion with no auxiliary lift as input. -/
theorem lemma_3_2_unit_periodic {g : Circle ≃ₜ Circle} (hg : PreservesUnitOrientation g) :
    (∃ n : ℕ, 0 < n ∧ ∃ z, IsPeriodicPt g n z) ↔
    ∃ q : ℚ, unitRotationNumber hg = ((q : ℝ) : AddCircle (1 : ℝ)) := by
  simpa only [unitOrientationLift_projects, unitRotationNumber] using
    lemma_3_2_unitCircle_periodic_rational (unitOrientationLift hg)
      (CircleDeg1Lift.toOrderIso (unitOrientationLift hg)).continuous

/-- Transport an invertible real lift to U(1). -/
def unitCircleHomeomorph (F : CircleDeg1Liftˣ) : Circle ≃ₜ Circle :=
  unitCircleEquiv.symm.trans ((circleHomeomorph F).trans unitCircleEquiv)

theorem unitCircleHomeomorph_positive (F : CircleDeg1Liftˣ) :
    PreservesUnitOrientation (unitCircleHomeomorph F) :=
  unitCircleMap_preservesOrientation F

theorem unitCircleHomeomorph_rotation (F : CircleDeg1Liftˣ) :
    unitRotationNumber (unitCircleHomeomorph_positive F) = rotationClass F :=
  unitRotationNumber_of_lift _ (f := F) (CircleDeg1Lift.toOrderIso F).continuous rfl

/-- The n-th iterate is positive, and its rotation number is n times that of g. -/
theorem lemma_3_2_unit_iterate {g : Circle ≃ₜ Circle} (hg : PreservesUnitOrientation g)
    (n : ℕ) : ∃ k : Circle ≃ₜ Circle, ∃ hk : PreservesUnitOrientation k,
      (k : Circle → Circle) = (g : Circle → Circle)^[n] ∧
      unitRotationNumber hk = n • unitRotationNumber hg := by
  let F := unitOrientationLift hg
  refine ⟨unitCircleHomeomorph (F ^ n), unitCircleHomeomorph_positive _, ?_, ?_⟩
  · change unitCircleMap ((F : CircleDeg1Lift) ^ n) = (g : Circle → Circle)^[n]
    funext z
    obtain ⟨x, rfl⟩ := unitCircleEquiv.surjective z
    have h := unitCircleMap_iterate F n x
    rw [show unitCircleMap F = g from unitOrientationLift_projects hg] at h
    rw [h, ← circleMap_pow]
    simp [unitCircleMap]
  · rw [unitCircleHomeomorph_rotation]
    exact lemma_3_2_rotation_iterate F n

/-- Rotation by θ turns, expressed as multiplication on the complex unit circle. -/
theorem lemma_3_2_unit_rigid (θ : ℝ) :
    ∃ k : Circle ≃ₜ Circle, ∃ hk : PreservesUnitOrientation k,
      (∀ z : Circle, k z = Circle.exp (2 * Real.pi * θ) * z) ∧
      unitRotationNumber hk = (θ : AddCircle (1 : ℝ)) := by
  let F := CircleDeg1Lift.translate (Multiplicative.ofAdd θ)
  refine ⟨unitCircleHomeomorph F, unitCircleHomeomorph_positive _, ?_, ?_⟩
  · intro z
    obtain ⟨x, rfl⟩ := unitCircleEquiv.surjective z
    rw [← coe_turn x, unitCircleEquiv_coe]
    change unitCircleMap F _ = _
    rw [unitCircleMap_projection]
    change Circle.exp (2 * Real.pi * (θ + turn x)) = _
    rw [mul_add, Circle.exp_add]
  · rw [unitCircleHomeomorph_rotation]
    exact lemma_3_2_rotation_translation θ

end

end ANNS.ChapterIII.Dynamics
