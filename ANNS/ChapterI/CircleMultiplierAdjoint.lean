module

public import ANNS.ChapterI.CircleWeakDerivatives
public import ANNS.ChapterI.CircleSobolevMultipliers

/-! # Actual smooth coefficient multiplication and its L² adjoint

The Fourier completion multiplier agrees with pointwise multiplication on
smooth functions. Its adjoint is multiplication by the complex conjugate,
proved from the actual Haar integral and density, without an adjoint premise.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1400000
open Set Function Topology MeasureTheory
open scoped lp ContDiff Classical ComplexConjugate

namespace ANNS.CircleSobolev
local instance : Fact (0 < 2*Real.pi) := ⟨circle_period_pos⟩

def smoothConjugate (a : smoothCircle) : smoothCircle :=
  ⟨⟨fun x ↦ conj (a.val x),Complex.conjCLE.continuous.comp a.val.continuous⟩,
    Complex.conjCLE.contDiff.comp (smoothCircle_contDiff a)⟩

theorem smoothConjugate_apply (a : smoothCircle) (x : AddCircle (2*Real.pi)) :
    (smoothConjugate a).val x=conj (a.val x) := rfl

theorem smoothConjugate_involutive (a : smoothCircle) :
    smoothConjugate (smoothConjugate a)=a := by
  apply smoothCircle_ext_lift
  intro t
  change conj (conj (a.val (t : AddCircle (2*Real.pi))))=_
  simp

theorem smoothConjugate_multiply (a f : smoothCircle) :
    smoothConjugate (smoothMultiplyLM a f)=
      smoothMultiplyLM (smoothConjugate a) (smoothConjugate f) := by
  apply smoothCircle_ext_lift
  intro t
  exact map_mul (starRingEnd ℂ) (a.val (t : AddCircle (2*Real.pi)))
    (f.val (t : AddCircle (2*Real.pi)))

theorem smoothMultiplier_pairing (a f g : smoothCircle) :
    inner ℂ (smoothFourierLM 0 (smoothMultiplyLM (smoothConjugate a) f))
      (smoothFourierLM 0 g)=
    inner ℂ (smoothFourierLM 0 f) (smoothFourierLM 0 (smoothMultiplyLM a g)) := by
  rw [← zeroFourierEquiv.inner_map_map,← zeroFourierEquiv.inner_map_map]
  simp only [zeroFourierEquiv_smooth,ContinuousMap.inner_toLp]
  apply integral_congr_ae
  filter_upwards [] with x
  change g.val x*conj (conj (a.val x)*f.val x)=a.val x*g.val x*conj (f.val x)
  simp only [map_mul,starRingEnd_self_apply]
  ring

theorem multiplier_pairing (a : smoothCircle) (u v : Space 0) :
    inner ℂ (multiplier 0 (smoothConjugate a) u) v=inner ℂ u (multiplier 0 a v) := by
  refine (smoothFourierLM_dense 0).induction ?_ (isClosed_eq (by fun_prop) (by fun_prop)) u
  rintro _ ⟨f,rfl⟩
  refine (smoothFourierLM_dense 0).induction ?_ (isClosed_eq (by fun_prop) (by fun_prop)) v
  rintro _ ⟨g,rfl⟩
  rw [multiplier_smooth,multiplier_smooth]
  exact smoothMultiplier_pairing a f g

theorem multiplier_multiply (k : ℕ) (a b : smoothCircle) (u : Space k) :
    multiplier k a (multiplier k b u)=multiplier k (smoothMultiplyLM a b) u := by
  refine (smoothFourierLM_dense k).induction ?_ (isClosed_eq (by fun_prop) (by fun_prop)) u
  rintro _ ⟨f,rfl⟩
  rw [multiplier_smooth,multiplier_smooth,multiplier_smooth]
  congr 1
  apply smoothCircle_ext_lift
  intro t
  exact (mul_assoc _ _ _).symm

theorem multiplier_commute (k : ℕ) (a b : smoothCircle) (u : Space k) :
    multiplier k a (multiplier k b u)=multiplier k b (multiplier k a u) := by
  rw [multiplier_multiply,multiplier_multiply]
  have h : smoothMultiplyLM a b=smoothMultiplyLM b a := by
    apply smoothCircle_ext_lift
    intro t
    exact mul_comm _ _
  rw [h]

theorem multiplier_reciprocal_right (k : ℕ) (a : smoothCircle)
    (ha : ∀ x,a.val x ≠ 0) (u : Space k) :
    multiplier k a (multiplier k (reciprocal a ha) u)=u := by
  rw [multiplier_commute,multiplier_reciprocal]

def circleMultiplier (a : smoothCircle) : CircleL2 →L[ℂ] CircleL2 :=
  zeroFourierEquiv.toContinuousLinearEquiv.toContinuousLinearMap.comp
    ((multiplier 0 a).comp zeroFourierEquiv.symm.toContinuousLinearEquiv.toContinuousLinearMap)

theorem circleMultiplier_smooth (a f : smoothCircle) :
    circleMultiplier a (ContinuousMap.toLp 2 (AddCircle.haarAddCircle (T := 2*Real.pi)) ℂ f.val)=
      ContinuousMap.toLp 2 (AddCircle.haarAddCircle (T := 2*Real.pi)) ℂ (smoothMultiplyLM a f).val := by
  rw [← zeroFourierEquiv_smooth,← zeroFourierEquiv_smooth]
  change zeroFourierEquiv (multiplier 0 a (zeroFourierEquiv.symm (zeroFourierEquiv (smoothFourierLM 0 f))))=_
  rw [LinearIsometryEquiv.symm_apply_apply,multiplier_smooth]

theorem circleMultiplier_pairing (a : smoothCircle) (u v : CircleL2) :
    inner ℂ (circleMultiplier (smoothConjugate a) u) v=inner ℂ u (circleMultiplier a v) := by
  obtain ⟨u,rfl⟩ := zeroFourierEquiv.surjective u
  obtain ⟨v,rfl⟩ := zeroFourierEquiv.surjective v
  change inner ℂ (zeroFourierEquiv (multiplier 0 (smoothConjugate a)
      (zeroFourierEquiv.symm (zeroFourierEquiv u)))) (zeroFourierEquiv v)=
    inner ℂ (zeroFourierEquiv u) (zeroFourierEquiv (multiplier 0 a
      (zeroFourierEquiv.symm (zeroFourierEquiv v))))
  simp only [LinearIsometryEquiv.symm_apply_apply,zeroFourierEquiv.inner_map_map]
  exact multiplier_pairing a u v

def smoothL2 : smoothCircle →ₗ[ℂ] CircleL2 :=
  zeroFourierEquiv.toLinearEquiv.toLinearMap.comp (smoothFourierLM 0)

theorem smoothL2_eq_toLp (f : smoothCircle) :
    smoothL2 f=ContinuousMap.toLp 2 (AddCircle.haarAddCircle (T := 2*Real.pi)) ℂ f.val :=
  zeroFourierEquiv_smooth f

theorem smoothL2_multiply (a f : smoothCircle) :
    smoothL2 (smoothMultiplyLM a f)=circleMultiplier a (smoothL2 f) := by
  simp only [smoothL2_eq_toLp,circleMultiplier_smooth]

theorem circleMultiplier_reciprocal_right (a : smoothCircle) (ha : ∀ x,a.val x ≠ 0)
    (u : CircleL2) : circleMultiplier a (circleMultiplier (reciprocal a ha) u)=u := by
  obtain ⟨u,rfl⟩ := zeroFourierEquiv.surjective u
  change zeroFourierEquiv (multiplier 0 a (zeroFourierEquiv.symm
    (zeroFourierEquiv (multiplier 0 (reciprocal a ha) (zeroFourierEquiv.symm (zeroFourierEquiv u))))))=_
  rw [LinearIsometryEquiv.symm_apply_apply,LinearIsometryEquiv.symm_apply_apply,
    multiplier_reciprocal_right]

theorem smoothConjugate_reciprocal_cancel (a : smoothCircle) (ha : ∀ x,a.val x ≠ 0)
    (f : smoothCircle) : smoothMultiplyLM (smoothConjugate a)
      (smoothMultiplyLM (smoothConjugate (reciprocal a ha)) f)=f := by
  apply smoothCircle_ext_lift
  intro t
  change conj (a.val (t : AddCircle (2*Real.pi)))*
    (conj ((a.val (t : AddCircle (2*Real.pi)))⁻¹)*f.val (t : AddCircle (2*Real.pi)))=_
  rw [← mul_assoc,← map_mul,mul_inv_cancel₀ (ha _),map_one,one_mul]

end ANNS.CircleSobolev
