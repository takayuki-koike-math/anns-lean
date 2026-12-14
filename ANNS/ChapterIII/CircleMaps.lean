module

public import ANNS.ChapterIII.RotationNumber
public import Mathlib.Analysis.Normed.Group.AddCircle
public import Mathlib.Topology.Connected.TotallyDisconnected
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.Topology.UniformSpace.HeineCantor

/-! # The circle quotient used in ANNS III.3.2

The circle is represented as `ℝ / ℤ`. A degree-one real lift induces an actual
circle map, and the rotation number is proved independent of continuous lifts.
-/

@[expose] public section

open Function Set Filter Topology

namespace ANNS.ChapterIII

/-- The projection of a degree-one real lift is 1-periodic. -/
theorem circleMap_periodic (f : CircleDeg1Lift) :
    Periodic (fun x : ℝ => (f x : AddCircle (1 : ℝ))) 1 := by
  intro x
  change (f (x + 1) : AddCircle (1 : ℝ)) = (f x : AddCircle (1 : ℝ))
  rw [f.map_add_one, AddCircle.coe_add_period]

/-- A monotone degree-one circle map, constructed from its real lift. -/
def circleMap (f : CircleDeg1Lift) : AddCircle (1 : ℝ) → AddCircle (1 : ℝ) :=
  (circleMap_periodic f).lift

@[simp] theorem circleMap_coe (f : CircleDeg1Lift) (x : ℝ) :
    circleMap f (x : AddCircle (1 : ℝ)) = (f x : AddCircle (1 : ℝ)) := rfl

/-- The quotient map induced by a continuous lift is continuous. -/
theorem circleMap_continuous {f : CircleDeg1Lift} (hf : Continuous f) :
    Continuous (circleMap f) := by
  apply continuous_quot_lift
  exact continuous_quotient_mk'.comp hf

/-- Two continuous lifts of the same circle map differ by a single integer. -/
theorem circleMap_eq_iff_integer_shift {f g : CircleDeg1Lift}
    (hf : Continuous f) (hg : Continuous g) :
    circleMap f = circleMap g ↔ ∃ m : ℤ, ∀ x : ℝ, f x = g x + m := by
  constructor
  · intro h
    have hzero (x : ℝ) : ((f x - g x : ℝ) : AddCircle (1 : ℝ)) = 0 := by
      rw [AddCircle.coe_sub, sub_eq_zero]
      exact congrFun h (x : AddCircle (1 : ℝ))
    let d : ℝ → AddSubgroup.zmultiples (1 : ℝ) := fun x =>
      ⟨f x - g x, (QuotientAddGroup.eq_zero_iff _).mp (hzero x)⟩
    have hd : Continuous d := (hf.sub hg).subtype_mk _
    have heq (x : ℝ) : f x - g x = f 0 - g 0 :=
      congrArg Subtype.val (hd.isConst_of_preconnectedSpace x 0)
    obtain ⟨m, hm⟩ := (AddCircle.coe_eq_zero_iff (1 : ℝ)).mp (hzero 0)
    refine ⟨m, fun x => ?_⟩
    simp only [zsmul_eq_mul, mul_one] at hm
    linarith [heq x]
  · rintro ⟨m, hm⟩
    funext x
    induction x using Quotient.inductionOn' with
    | h x =>
      simp only [circleMap_coe, hm]
      rw [AddCircle.coe_add]
      have hmzero : ((m : ℝ) : AddCircle (1 : ℝ)) = 0 :=
        (AddCircle.coe_eq_zero_iff _).mpr ⟨m, by simp⟩
      rw [hmzero, add_zero]

/-- ANNS III.3.2: the rotation class associated with a real lift. -/
noncomputable def rotationClass (f : CircleDeg1Lift) : AddCircle (1 : ℝ) :=
  (f.translationNumber : AddCircle (1 : ℝ))

/-- ANNS III.3.2: the rotation class depends only on the circle map. -/
theorem lemma_3_2_lift_independent {f g : CircleDeg1Lift}
    (hf : Continuous f) (hg : Continuous g) (h : circleMap f = circleMap g) :
    rotationClass f = rotationClass g := by
  obtain ⟨m, hm⟩ := (circleMap_eq_iff_integer_shift hf hg).mp h
  have heq : f = (CircleDeg1Lift.translate (Multiplicative.ofAdd (m : ℝ)) : CircleDeg1Lift) * g := by
    ext x
    simpa [CircleDeg1Lift.mul_apply, add_comm] using hm x
  unfold rotationClass
  rw [heq, lemma_3_2_integer_shift, AddCircle.coe_add]
  have hmzero : ((m : ℝ) : AddCircle (1 : ℝ)) = 0 :=
    (AddCircle.coe_eq_zero_iff _).mpr ⟨m, by simp⟩
  rw [hmzero, zero_add]

/-- Composition of real lifts descends to composition on the circle. -/
@[simp] theorem circleMap_mul (f g : CircleDeg1Lift) :
    circleMap (f * g) = circleMap f ∘ circleMap g := by
  funext x
  induction x using Quotient.inductionOn' with
  | h x => rfl

@[simp] theorem circleMap_one : circleMap 1 = id := by
  funext x
  induction x using Quotient.inductionOn' with
  | h x => rfl

/-- Powers of lifts induce iterates of the circle map. -/
theorem circleMap_pow (f : CircleDeg1Lift) (n : ℕ) :
    circleMap (f ^ n) = (circleMap f)^[n] := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ', circleMap_mul, ih, Function.iterate_succ']

/-- An invertible degree-one lift induces a homeomorphism of the circle. -/
def circleHomeomorph (f : CircleDeg1Liftˣ) : AddCircle (1 : ℝ) ≃ₜ AddCircle (1 : ℝ) where
  toFun := circleMap f
  invFun := circleMap ↑f⁻¹
  left_inv x := by
    have h := congrFun (circleMap_mul (f⁻¹ : CircleDeg1Liftˣ) f) x
    simpa using h.symm
  right_inv x := by
    have h := congrFun (circleMap_mul f (f⁻¹ : CircleDeg1Liftˣ)) x
    simpa using h.symm
  continuous_toFun := circleMap_continuous (CircleDeg1Lift.toOrderIso f).continuous
  continuous_invFun := circleMap_continuous (CircleDeg1Lift.toOrderIso f⁻¹).continuous

/-- ANNS III.3.2: iteration multiplies the rotation class. -/
theorem lemma_3_2_rotation_iterate (f : CircleDeg1Lift) (n : ℕ) :
    rotationClass (f ^ n) = n • rotationClass f := by
  simp only [rotationClass, lemma_3_2_iterate, ← nsmul_eq_mul, AddCircle.coe_nsmul]

/-- ANNS III.3.2: invariance under orientation-preserving conjugacy represented by a lift. -/
theorem lemma_3_2_rotation_conjugacy (h : CircleDeg1Liftˣ) (f : CircleDeg1Lift) :
    rotationClass (↑h * f * ↑h⁻¹) = rotationClass f := by
  simp only [rotationClass, lemma_3_2_conjugacy]

/-- ANNS III.3.2: rotation class of a rigid rotation. -/
theorem lemma_3_2_rotation_translation (θ : ℝ) :
    rotationClass (CircleDeg1Lift.translate (Multiplicative.ofAdd θ)) =
      (θ : AddCircle (1 : ℝ)) := by
  simp only [rotationClass, lemma_3_2_translation]

/-- A continuous real function that stays close to zero modulo integers and starts
close to zero stays in the same interval around zero everywhere. -/
theorem abs_lt_of_circle_norm_lt {d : ℝ → ℝ} (hd : Continuous d)
    {ε : ℝ} (hε : 0 < ε) (hhalf : ε ≤ 1 / 2)
    (hzero : |d 0| < ε) (hc : ∀ x, ‖(d x : AddCircle (1 : ℝ))‖ < ε) :
    ∀ x, |d x| < ε := by
  have hnorm (r : ℝ) (hr : |r| ≤ 1 / 2) : ‖(r : AddCircle (1 : ℝ))‖ = |r| :=
    (AddCircle.norm_coe_eq_abs_iff 1 one_ne_zero).mpr (by simpa using hr)
  intro x
  apply abs_lt.mpr
  constructor
  · by_contra hx
    have hx' : d x ≤ -ε := le_of_not_gt hx
    obtain ⟨y, hy⟩ := intermediate_value_univ x 0 hd
      (show -ε ∈ Icc (d x) (d 0) from ⟨hx', (abs_lt.mp hzero).1.le⟩)
    have h := hc y
    rw [hy, hnorm (-ε) (by simpa [abs_of_pos hε] using hhalf), abs_neg, abs_of_pos hε] at h
    exact (lt_irrefl ε) h
  · by_contra hx
    have hx' : ε ≤ d x := le_of_not_gt hx
    obtain ⟨y, hy⟩ := intermediate_value_univ 0 x hd
      (show ε ∈ Icc (d 0) (d x) from ⟨(abs_lt.mp hzero).2.le, hx'⟩)
    have h := hc y
    rw [hy, hnorm ε (by simpa [abs_of_pos hε] using hhalf), abs_of_pos hε] at h
    exact (lt_irrefl ε) h

/-- Normalize a lift near another one by subtracting the nearest integer at zero. -/
noncomputable def normalizedLift (f g : CircleDeg1Lift) : CircleDeg1Lift :=
  (CircleDeg1Lift.translate (Multiplicative.ofAdd (-(round (f 0 - g 0) : ℝ))) : CircleDeg1Lift) * f

@[simp] theorem normalizedLift_apply (f g : CircleDeg1Lift) (x : ℝ) :
    normalizedLift f g x = f x - round (f 0 - g 0) := by
  simp [normalizedLift, CircleDeg1Lift.mul_apply, sub_eq_neg_add, add_comm]

theorem normalizedLift_continuous {f g : CircleDeg1Lift} (hf : Continuous f) :
    Continuous (normalizedLift f g) := by
  rw [show (normalizedLift f g : ℝ → ℝ) =
    (fun x : ℝ => f x - (round (f 0 - g 0) : ℝ)) from funext (normalizedLift_apply f g)]
  exact hf.sub continuous_const

theorem circleMap_normalizedLift {f g : CircleDeg1Lift}
    (hf : Continuous f) : circleMap (normalizedLift f g) = circleMap f := by
  apply (circleMap_eq_iff_integer_shift (normalizedLift_continuous hf) hf).mpr
  exact ⟨-round (f 0 - g 0), fun x => by simp [sub_eq_add_neg]⟩

/-- Uniformly close circle maps have uniformly close normalized lifts. -/
theorem normalizedLift_close {f g : CircleDeg1Lift} (hf : Continuous f) (hg : Continuous g)
    {ε : ℝ} (hε : 0 < ε) (hhalf : ε ≤ 1 / 2)
    (h : ∀ z, dist (circleMap f z) (circleMap g z) < ε) :
    ∀ x, |normalizedLift f g x - g x| < ε := by
  apply abs_lt_of_circle_norm_lt ((normalizedLift_continuous hf).sub hg) hε hhalf
  · have h0 := h (0 : AddCircle (1 : ℝ))
    change dist ((f 0 : ℝ) : AddCircle (1 : ℝ)) (g 0 : AddCircle (1 : ℝ)) < ε at h0
    rw [dist_eq_norm, ← AddCircle.coe_sub, AddCircle.norm_eq] at h0
    simp only [inv_one, one_mul, mul_one] at h0
    change |normalizedLift f g 0 - g 0| < ε
    rw [normalizedLift_apply]
    convert h0 using 1
    congr 1
    ring
  · intro x
    have hx := h (x : AddCircle (1 : ℝ))
    have heq := congrFun (circleMap_normalizedLift (g := g) hf) (x : AddCircle (1 : ℝ))
    rw [← heq] at hx
    change ‖((normalizedLift f g x - g x : ℝ) : AddCircle (1 : ℝ))‖ < ε
    rw [AddCircle.coe_sub]
    simpa only [dist_eq_norm, circleMap_coe] using hx

/-- ANNS III.3.2: uniform convergence on the circle yields uniform convergence
of the normalized real lifts. -/
theorem normalizedLift_tendstoUniformly {F : ℕ → CircleDeg1Lift} {f : CircleDeg1Lift}
    (hF : ∀ j, Continuous (F j)) (hf : Continuous f)
    (h : TendstoUniformly (fun j => circleMap (F j)) (circleMap f) atTop) :
    TendstoUniformly (fun j x => normalizedLift (F j) f x) f atTop := by
  apply Metric.tendstoUniformly_iff.mpr
  intro ε hε
  let δ := min ε (1 / 4)
  have hδ : 0 < δ := lt_min hε (by norm_num)
  filter_upwards [Metric.tendstoUniformly_iff.mp h δ hδ] with j hj
  intro x
  have hb := normalizedLift_close (hF j) hf hδ
    (show δ ≤ 1 / 2 from (min_le_right _ _).trans (by norm_num))
    (fun z => by simpa only [dist_comm] using hj z) x
  rw [Real.dist_eq, abs_sub_comm]
  exact hb.trans_le (min_le_left _ _)

/-- ANNS III.3.2: continuity of the rotation class under uniform convergence
of the induced circle maps. Arbitrary continuous lifts may be used. -/
theorem lemma_3_2_rotation_continuity {F : ℕ → CircleDeg1Lift} {f : CircleDeg1Lift}
    (hF : ∀ j, Continuous (F j)) (hf : Continuous f)
    (h : TendstoUniformly (fun j => circleMap (F j)) (circleMap f) atTop) :
    Tendsto (fun j => rotationClass (F j)) atTop (𝓝 (rotationClass f)) := by
  have hreal := lemma_3_2_continuity_lifts hf (normalizedLift_tendstoUniformly hF hf h)
  have hquot := (AddCircle.continuous_mk' (1 : ℝ)).continuousAt.tendsto.comp hreal
  have heq (j : ℕ) : rotationClass (normalizedLift (F j) f) = rotationClass (F j) :=
    lemma_3_2_lift_independent (normalizedLift_continuous (hF j)) (hF j)
      (circleMap_normalizedLift (hF j))
  change Tendsto (fun j => rotationClass (normalizedLift (F j) f)) atTop
    (𝓝 (rotationClass f)) at hquot
  simpa only [heq] using hquot

/-- A circle point returns after `n > 0` steps iff `n` kills the rotation class. -/
theorem lemma_3_2_periodic_order (f : CircleDeg1Lift) (hf : Continuous f)
    (n : ℕ) (hn : 0 < n) :
    (∃ z, IsPeriodicPt (circleMap f) n z) ↔ n • rotationClass f = 0 := by
  have hnreal : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  constructor
  · rintro ⟨z, hz⟩
    induction z using Quotient.inductionOn' with
    | h x =>
      change (circleMap f)^[n] (x : AddCircle (1 : ℝ)) = (x : AddCircle (1 : ℝ)) at hz
      rw [← circleMap_pow] at hz
      have hzero : (((f ^ n) x - x : ℝ) : AddCircle (1 : ℝ)) = 0 := by
        rw [AddCircle.coe_sub, sub_eq_zero]
        exact hz
      obtain ⟨m, hm⟩ := (AddCircle.coe_eq_zero_iff (1 : ℝ)).mp hzero
      simp only [zsmul_eq_mul, mul_one] at hm
      have ht := (lemma_3_2_periodic f hf m n hn).mpr ⟨x, by linarith⟩
      rw [rotationClass, ← AddCircle.coe_nsmul, nsmul_eq_mul, ht,
        mul_div_cancel₀ _ hnreal]
      exact (AddCircle.coe_eq_zero_iff _).mpr ⟨m, by simp⟩
  · intro h
    rw [rotationClass, ← AddCircle.coe_nsmul, nsmul_eq_mul] at h
    obtain ⟨m, hm⟩ := (AddCircle.coe_eq_zero_iff (1 : ℝ)).mp h
    simp only [zsmul_eq_mul, mul_one] at hm
    have ht : f.translationNumber = (m : ℝ) / n :=
      (eq_div_iff hnreal).mpr (by linarith)
    obtain ⟨x, hx⟩ := (lemma_3_2_periodic f hf m n hn).mp ht
    refine ⟨(x : AddCircle (1 : ℝ)), ?_⟩
    change (circleMap f)^[n] (x : AddCircle (1 : ℝ)) = (x : AddCircle (1 : ℝ))
    rw [← circleMap_pow, circleMap_coe, hx, AddCircle.coe_add]
    have hmzero : ((m : ℝ) : AddCircle (1 : ℝ)) = 0 :=
      (AddCircle.coe_eq_zero_iff _).mpr ⟨m, by simp⟩
    rw [hmzero, add_zero]

/-- ANNS III.3.2: a periodic point exists iff the rotation class has finite order. -/
theorem lemma_3_2_circle_periodic (f : CircleDeg1Lift) (hf : Continuous f) :
    (∃ n : ℕ, 0 < n ∧ ∃ z, IsPeriodicPt (circleMap f) n z) ↔
      IsOfFinAddOrder (rotationClass f) := by
  rw [isOfFinAddOrder_iff_nsmul_eq_zero]
  exact exists_congr fun n => and_congr_right fun hn => lemma_3_2_periodic_order f hf n hn

/-- Finite-order rotation classes are precisely the classes in `ℚ / ℤ`. -/
theorem rotationClass_finite_iff_rational (f : CircleDeg1Lift) :
    IsOfFinAddOrder (rotationClass f) ↔
      ∃ q : ℚ, rotationClass f = ((q : ℝ) : AddCircle (1 : ℝ)) := by
  constructor
  · intro h
    obtain ⟨q, hq⟩ := (AddCircle.isOfFinAddOrder_iff_exists_rat_eq_div
      (p := (1 : ℝ)) (a := f.translationNumber)).mp h
    exact ⟨q, congrArg (fun x : ℝ => (x : AddCircle (1 : ℝ))) (by simpa using hq.symm)⟩
  · rintro ⟨q, hq⟩
    rw [hq]
    exact (AddCircle.isOfFinAddOrder_iff_exists_rat_eq_div (p := (1 : ℝ))).mpr
      ⟨q, by simp⟩

/-- ANNS III.3.2: periodic point iff rational rotation number, on the quotient circle. -/
theorem lemma_3_2_circle_periodic_rational (f : CircleDeg1Lift) (hf : Continuous f) :
    (∃ n : ℕ, 0 < n ∧ ∃ z, IsPeriodicPt (circleMap f) n z) ↔
      ∃ q : ℚ, rotationClass f = ((q : ℝ) : AddCircle (1 : ℝ)) :=
  (lemma_3_2_circle_periodic f hf).trans (rotationClass_finite_iff_rational f)

/-- The explicit bridge between `ℝ / ℤ` and the unit complex circle `U(1)`. -/
noncomputable def unitCircleEquiv : AddCircle (1 : ℝ) ≃ₜ Circle :=
  AddCircle.homeomorphCircle one_ne_zero

@[simp] theorem unitCircleEquiv_coe (x : ℝ) :
    unitCircleEquiv (x : AddCircle (1 : ℝ)) = Circle.exp (2 * Real.pi * x) := by
  simp [unitCircleEquiv, AddCircle.homeomorphCircle_apply, AddCircle.toCircle_apply_mk]

/-- The unit-complex-circle map associated with a lift; its projection is the one in ANNS. -/
noncomputable def unitCircleMap (f : CircleDeg1Lift) : Circle → Circle :=
  unitCircleEquiv ∘ circleMap f ∘ unitCircleEquiv.symm

@[simp] theorem unitCircleMap_projection (f : CircleDeg1Lift) (x : ℝ) :
    unitCircleMap f (Circle.exp (2 * Real.pi * x)) = Circle.exp (2 * Real.pi * f x) := by
  rw [← unitCircleEquiv_coe x, unitCircleMap, Function.comp_apply, Function.comp_apply,
    Homeomorph.symm_apply_apply, circleMap_coe, unitCircleEquiv_coe]

/-- Equal maps of `U(1)` induce equal maps of `ℝ / ℤ`. -/
theorem unitCircleMap_injective_on_circleMaps {f g : CircleDeg1Lift}
    (h : unitCircleMap f = unitCircleMap g) : circleMap f = circleMap g := by
  funext z
  apply unitCircleEquiv.injective
  simpa [unitCircleMap] using congrFun h (unitCircleEquiv z)

/-- ANNS III.3.2: independence of continuous lifts for the `U(1)` model. -/
theorem lemma_3_2_unitCircle_lift_independent {f g : CircleDeg1Lift}
    (hf : Continuous f) (hg : Continuous g) (h : unitCircleMap f = unitCircleMap g) :
    rotationClass f = rotationClass g :=
  lemma_3_2_lift_independent hf hg (unitCircleMap_injective_on_circleMaps h)

/-- ANNS III.3.2: continuity with uniform convergence measured on `U(1)`. -/
theorem lemma_3_2_unitCircle_continuity {F : ℕ → CircleDeg1Lift} {f : CircleDeg1Lift}
    (hF : ∀ j, Continuous (F j)) (hf : Continuous f)
    (h : TendstoUniformly (fun j => unitCircleMap (F j)) (unitCircleMap f) atTop) :
    Tendsto (fun j => rotationClass (F j)) atTop (𝓝 (rotationClass f)) := by
  have hu := (CompactSpace.uniformContinuous_of_continuous
    unitCircleEquiv.symm.continuous).comp_tendstoUniformly
    (h.comp unitCircleEquiv)
  apply lemma_3_2_rotation_continuity hF hf
  simpa only [unitCircleMap, Function.comp_def, Homeomorph.symm_apply_apply] using hu

/-- The quotient-circle and unit-circle models have the same iterates. -/
theorem unitCircleMap_iterate (f : CircleDeg1Lift) (n : ℕ) (z : AddCircle (1 : ℝ)) :
    (unitCircleMap f)^[n] (unitCircleEquiv z) = unitCircleEquiv ((circleMap f)^[n] z) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih]
    simp [unitCircleMap]

/-- ANNS III.3.2: periodic point iff rational rotation class, on `U(1)`. -/
theorem lemma_3_2_unitCircle_periodic_rational (f : CircleDeg1Lift) (hf : Continuous f) :
    (∃ n : ℕ, 0 < n ∧ ∃ z, IsPeriodicPt (unitCircleMap f) n z) ↔
      ∃ q : ℚ, rotationClass f = ((q : ℝ) : AddCircle (1 : ℝ)) := by
  rw [← lemma_3_2_circle_periodic_rational f hf]
  apply exists_congr
  intro n
  apply and_congr_right
  intro _
  constructor
  · rintro ⟨z, hz⟩
    refine ⟨unitCircleEquiv.symm z, ?_⟩
    change (circleMap f)^[n] (unitCircleEquiv.symm z) = unitCircleEquiv.symm z
    apply unitCircleEquiv.injective
    rw [← unitCircleMap_iterate, Homeomorph.apply_symm_apply]
    exact hz
  · rintro ⟨z, hz⟩
    refine ⟨unitCircleEquiv z, ?_⟩
    change (unitCircleMap f)^[n] (unitCircleEquiv z) = unitCircleEquiv z
    rw [unitCircleMap_iterate, hz.eq]

end ANNS.ChapterIII
