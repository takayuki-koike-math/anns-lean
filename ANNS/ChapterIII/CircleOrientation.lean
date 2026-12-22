module

public import ANNS.ChapterIII.CircleMaps

/-!
# ANNS III.3.2 — positive circular order and increasing real lifts

The order of a triple is read from its two positive arc lengths in turns, without
assuming a lift. A canonical lift sends zero to the representative in [0,1).
-/

@[expose] public section

open Function Set

namespace ANNS.ChapterIII.Dynamics

noncomputable section

/-- Counterclockwise displacement in turns, using the half-open unit interval. -/
def turn (a : AddCircle (1 : ℝ)) : ℝ := (AddCircle.equivIco 1 0 a).val

private theorem turn_mem (a : AddCircle (1 : ℝ)) : turn a ∈ Ico (0 : ℝ) 1 := by
  have h := (AddCircle.equivIco (1 : ℝ) 0 a).property
  exact ⟨h.1, lt_of_lt_of_eq h.2 (zero_add _)⟩

theorem turn_nonneg (a : AddCircle (1 : ℝ)) : 0 ≤ turn a := (turn_mem a).1

theorem turn_lt_one (a : AddCircle (1 : ℝ)) : turn a < 1 := (turn_mem a).2

@[simp] theorem coe_turn (a : AddCircle (1 : ℝ)) :
    (turn a : AddCircle (1 : ℝ)) = a :=
  AddCircle.coe_equivIco

theorem turn_coe_of_mem {x : ℝ} (h : x ∈ Ico (0 : ℝ) 1) :
    turn (x : AddCircle (1 : ℝ)) = x := by
  exact AddCircle.equivIco_coe_of_mem (by simpa only [zero_add] using h)

@[simp] theorem turn_zero : turn 0 = 0 := by
  simpa using turn_coe_of_mem (x := 0) ⟨le_rfl, zero_lt_one⟩

theorem turn_pos {a : AddCircle (1 : ℝ)} (h : a ≠ 0) : 0 < turn a := by
  refine lt_of_le_of_ne (turn_nonneg a) ?_
  intro ha
  apply h
  rw [← coe_turn a, ← ha, AddCircle.coe_zero]

/-- Strict cyclic order, with the first point as the cut. -/
def PositiveTriple (a b c : AddCircle (1 : ℝ)) : Prop :=
  0 < turn (b - a) ∧ turn (b - a) < turn (c - a)

/-- Orientation preservation phrased solely in terms of the circle. -/
def PreservesOrientation (g : AddCircle (1 : ℝ) → AddCircle (1 : ℝ)) : Prop :=
  ∀ ⦃a b c⦄, PositiveTriple a b c → PositiveTriple (g a) (g b) (g c)

/-- Explicit lift with the value at zero in [0,1). -/
def liftFormula (g : AddCircle (1 : ℝ) → AddCircle (1 : ℝ)) (x : ℝ) : ℝ :=
  turn (g 0) + ⌊x⌋ + turn (g x - g 0)

@[simp] theorem liftFormula_zero (g : AddCircle (1 : ℝ) → AddCircle (1 : ℝ)) :
    liftFormula g 0 = turn (g 0) := by
  simp [liftFormula]

theorem liftFormula_add_one (g : AddCircle (1 : ℝ) → AddCircle (1 : ℝ)) (x : ℝ) :
    liftFormula g (x+1) = liftFormula g x + 1 := by
  simp only [liftFormula, Int.floor_add_one, Int.cast_add, Int.cast_one, AddCircle.coe_add_period]
  ring

theorem liftFormula_projects (g : AddCircle (1 : ℝ) → AddCircle (1 : ℝ)) (x : ℝ) :
    (liftFormula g x : AddCircle (1 : ℝ)) = g x := by
  have h : ((⌊x⌋ : ℝ) : AddCircle (1 : ℝ)) = 0 :=
    (AddCircle.coe_eq_zero_iff (1 : ℝ)).mpr ⟨⌊x⌋, by simp⟩
  simp only [liftFormula, AddCircle.coe_add, coe_turn, h]
  abel

private theorem turn_real (x : ℝ) : turn (x : AddCircle (1 : ℝ)) = x - ⌊x⌋ := by
  have h := turn_coe_of_mem (x := Int.fract x) ⟨Int.fract_nonneg x, Int.fract_lt_one x⟩
  rw [AddCircle.coe_fract] at h
  exact h

theorem liftFormula_strictMono {g : AddCircle (1 : ℝ) ≃ₜ AddCircle (1 : ℝ)}
    (hg : PreservesOrientation g) : StrictMono (liftFormula g) := by
  intro x y hxy
  unfold liftFormula
  rcases (Int.floor_mono hxy.le).eq_or_lt with he | hl
  · have ht : turn (x : AddCircle (1 : ℝ)) < turn (y : AddCircle (1 : ℝ)) := by
      rw [turn_real, turn_real, he]
      linarith
    rw [he]
    apply (add_lt_add_iff_left _).mpr
    by_cases hx : (x : AddCircle (1 : ℝ)) = 0
    · have hy : (y : AddCircle (1 : ℝ)) ≠ 0 := by
        intro hy
        rw [hx, hy] at ht
        exact lt_irrefl _ ht
      rw [hx, sub_self, turn_zero]
      exact turn_pos (sub_ne_zero.mpr (g.injective.ne hy))
    · have h : PositiveTriple 0 (x : AddCircle (1 : ℝ)) (y : AddCircle (1 : ℝ)) := by
        simpa only [PositiveTriple, sub_zero] using And.intro (turn_pos hx) ht
      exact (hg h).2
  · have hstep : (⌊x⌋ : ℝ) + 1 ≤ ⌊y⌋ := by exact_mod_cast (Int.add_one_le_iff.mpr hl)
    linarith [turn_lt_one (g x - g 0), turn_nonneg (g y - g 0)]

/-- A positive homeomorphism lifts to a monotone degree-one map. -/
def positiveLift {g : AddCircle (1 : ℝ) ≃ₜ AddCircle (1 : ℝ)}
    (hg : PreservesOrientation g) : CircleDeg1Lift where
  toFun := liftFormula g
  monotone' := (liftFormula_strictMono hg).monotone
  map_add_one' := liftFormula_add_one g

theorem positiveLift_bijective {g : AddCircle (1 : ℝ) ≃ₜ AddCircle (1 : ℝ)}
    (hg : PreservesOrientation g) : Bijective (positiveLift hg) := by
  refine ⟨(liftFormula_strictMono hg).injective, ?_⟩
  intro y
  let x := turn (g.symm y)
  have h : ((y - positiveLift hg x : ℝ) : AddCircle (1 : ℝ)) = 0 := by
    rw [AddCircle.coe_sub, sub_eq_zero]
    change (y : AddCircle (1 : ℝ)) = (liftFormula g x : AddCircle (1 : ℝ))
    rw [liftFormula_projects]
    simp [x]
  obtain ⟨m, hm⟩ := (AddCircle.coe_eq_zero_iff (1 : ℝ)).mp h
  simp only [zsmul_eq_mul, mul_one] at hm
  refine ⟨x + m, ?_⟩
  rw [CircleDeg1Lift.map_add_int, hm]
  ring

/-- The normalized invertible lift obtained from positive circular order. -/
def orientationLift {g : AddCircle (1 : ℝ) ≃ₜ AddCircle (1 : ℝ)}
    (hg : PreservesOrientation g) : CircleDeg1Liftˣ :=
  (CircleDeg1Lift.isUnit_iff_bijective.mpr (positiveLift_bijective hg)).unit

theorem orientationLift_apply {g : AddCircle (1 : ℝ) ≃ₜ AddCircle (1 : ℝ)}
    (hg : PreservesOrientation g) (x : ℝ) :
    (orientationLift hg : CircleDeg1Lift) x = liftFormula g x := rfl

theorem orientationLift_projects {g : AddCircle (1 : ℝ) ≃ₜ AddCircle (1 : ℝ)}
    (hg : PreservesOrientation g) :
    circleMap (orientationLift hg) = g := by
  funext a
  rw [← coe_turn a, circleMap_coe, orientationLift_apply, liftFormula_projects]

/-- An arc of length less than one maps to the arc obtained from the real lift. -/
theorem turn_map_sub (f : CircleDeg1Liftˣ) (a b : AddCircle (1 : ℝ)) :
    turn (circleMap f b - circleMap f a) =
      (f : CircleDeg1Lift) (turn a + turn (b - a)) - (f : CircleDeg1Lift) (turn a) := by
  have hs : StrictMono (f : CircleDeg1Lift) := (CircleDeg1Lift.toOrderIso f).strictMono
  have hl : (f : CircleDeg1Lift) (turn a) ≤
      (f : CircleDeg1Lift) (turn a + turn (b - a)) :=
    hs.monotone (le_add_of_nonneg_right (turn_nonneg _))
  have hu : (f : CircleDeg1Lift) (turn a + turn (b - a)) <
      (f : CircleDeg1Lift) (turn a + 1) :=
    hs (by linarith [turn_lt_one (b-a)])
  rw [CircleDeg1Lift.map_add_one] at hu
  rw [← turn_coe_of_mem (x := (f : CircleDeg1Lift) (turn a + turn (b - a)) -
    (f : CircleDeg1Lift) (turn a)) ⟨sub_nonneg.mpr hl, by linarith⟩]
  rw [AddCircle.coe_sub, ← circleMap_coe, ← circleMap_coe, AddCircle.coe_add,
    coe_turn, coe_turn, show a + (b - a) = b by abel]

theorem circleMap_preservesOrientation (f : CircleDeg1Liftˣ) :
    PreservesOrientation (circleMap f) := by
  intro a b c h
  have hs : StrictMono (f : CircleDeg1Lift) := (CircleDeg1Lift.toOrderIso f).strictMono
  obtain ⟨h₁,h₂⟩ := h
  unfold PositiveTriple
  rw [turn_map_sub, turn_map_sub]
  exact ⟨sub_pos.mpr (hs (by linarith)), by linarith [hs (show
    turn a + turn (b-a) < turn a + turn (c-a) by linarith)]⟩

/-- ANNS III.3.2. The lift condition is equivalent to preserving cyclic order. -/
theorem orientation_iff_lift (g : AddCircle (1 : ℝ) ≃ₜ AddCircle (1 : ℝ)) :
    PreservesOrientation g ↔ ∃ f : CircleDeg1Liftˣ, circleMap f = g := by
  constructor
  · intro hg
    exact ⟨orientationLift hg, orientationLift_projects hg⟩
  · rintro ⟨f, hf⟩
    rw [← hf]
    exact circleMap_preservesOrientation f

/-- Positive cyclic order on the unit circle, using counterclockwise angles. -/
def UnitPositiveTriple (a b c : Circle) : Prop :=
  PositiveTriple (unitCircleEquiv.symm a) (unitCircleEquiv.symm b) (unitCircleEquiv.symm c)

/-- Orientation preservation on U(1), expressed without any hypothesis on real lifts. -/
def PreservesUnitOrientation (g : Circle → Circle) : Prop :=
  ∀ ⦃a b c⦄, UnitPositiveTriple a b c → UnitPositiveTriple (g a) (g b) (g c)

def toTurns (g : Circle ≃ₜ Circle) : AddCircle (1 : ℝ) ≃ₜ AddCircle (1 : ℝ) :=
  unitCircleEquiv.trans (g.trans unitCircleEquiv.symm)

theorem orientation_toTurns {g : Circle ≃ₜ Circle} (hg : PreservesUnitOrientation g) :
    PreservesOrientation (toTurns g) := by
  intro a b c h
  have hh : UnitPositiveTriple (unitCircleEquiv a) (unitCircleEquiv b) (unitCircleEquiv c) := by
    simpa only [UnitPositiveTriple, Homeomorph.symm_apply_apply] using h
  exact hg hh

def unitOrientationLift {g : Circle ≃ₜ Circle}
    (hg : PreservesUnitOrientation g) : CircleDeg1Liftˣ :=
  orientationLift (orientation_toTurns hg)

theorem unitOrientationLift_projects {g : Circle ≃ₜ Circle} (hg : PreservesUnitOrientation g) :
    unitCircleMap (unitOrientationLift hg) = g := by
  funext a
  unfold unitCircleMap unitOrientationLift
  rw [orientationLift_projects]
  simp [toTurns]

theorem unitCircleMap_preservesOrientation (f : CircleDeg1Liftˣ) :
    PreservesUnitOrientation (unitCircleMap f) := by
  intro a b c h
  simp only [UnitPositiveTriple, unitCircleMap, comp_apply, Homeomorph.symm_apply_apply]
  exact circleMap_preservesOrientation f h

theorem unitOrientation_iff_lift (g : Circle ≃ₜ Circle) :
    PreservesUnitOrientation g ↔ ∃ f : CircleDeg1Liftˣ, unitCircleMap f = g := by
  constructor
  · intro hg
    exact ⟨unitOrientationLift hg, unitOrientationLift_projects hg⟩
  · rintro ⟨f, hf⟩
    rw [← hf]
    exact unitCircleMap_preservesOrientation f

/-- The projection p(x) is exp(2πix), as in ANNS. -/
theorem unitOrientationLift_projection {g : Circle ≃ₜ Circle}
    (hg : PreservesUnitOrientation g) (x : ℝ) :
    Circle.exp (2 * Real.pi * (unitOrientationLift hg : CircleDeg1Lift) x) =
    g (Circle.exp (2 * Real.pi * x)) := by
  rw [← unitCircleMap_projection, unitOrientationLift_projects]

end

end ANNS.ChapterIII.Dynamics
