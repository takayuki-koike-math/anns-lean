module

public import ANNS.ChapterI.CircleDerivativeGeometry

/-! # The actual circle kernel and smooth orthogonal decomposition

The kernel is exactly the constant functions. Every smooth section splits
into its constant mean and a zero-mean derivative, orthogonally in actual L².
The closed smooth range uses the native Frechet topology established earlier.
This completes the circle pure-derivative case of I.8.32, without adding a
weak regularity or adjoint-domain premise for this case.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1400000
open Set Function Topology Bundle MeasureTheory
open scoped lp ContDiff Manifold Classical ComplexConjugate

namespace ANNS.CircleSobolev
local instance : Fact (0 < 2*Real.pi) := ⟨circle_period_pos⟩

theorem weakCircleDerivative_iff_coefficient (m : ℕ) (u v : CircleL2) :
    HasWeakCircleDerivative m u v ↔ ∀ n : ℤ,
      ((n : ℂ)*Complex.I)^m*coefficient 0 (zeroFourierEquiv.symm u) n=
        coefficient 0 (zeroFourierEquiv.symm v) n := by
  constructor
  · exact weakCircleDerivative_coefficient
  · intro h
    obtain ⟨w,hw,hd⟩ := coefficient_derivative_lift m (zeroFourierEquiv.symm u)
      (zeroFourierEquiv.symm v) h
    rw [weakCircleDerivative_iff_sobolev]
    refine ⟨w,?_,?_⟩
    · change zeroFourierEquiv (lower (Nat.zero_le (0+m)) w)=u
      rw [hw,LinearIsometryEquiv.apply_symm_apply]
    · rw [hd,LinearIsometryEquiv.apply_symm_apply]

theorem circleConstantProjection_coefficient (u : CircleL2) (n : ℤ) :
    coefficient 0 (zeroFourierEquiv.symm (circleConstantProjection u)) n=
      if n=0 then coefficient 0 (zeroFourierEquiv.symm u) 0 else 0 := by
  change coefficient 0 (zeroFourierEquiv.symm (zeroFourierEquiv (constantMode 0 (zeroFourierEquiv.symm u)))) n=_
  rw [LinearIsometryEquiv.symm_apply_apply,constantMode_coefficient]

theorem circleDerivative_kernel_iff {m : ℕ} (hm : 0 < m) (u : CircleL2) :
    u ∈ (circleDerivative m).ker ↔ circleConstantProjection u=u := by
  have hk : u ∈ (circleDerivative m).ker ↔ (u,0) ∈ (circleDerivative m).graph := by
    rw [LinearPMap.mem_ker_iff,LinearPMap.mem_graph_iff]
    constructor
    · rintro ⟨x,hx,hz⟩; exact ⟨x,hx.symm,hz⟩
    · rintro ⟨x,hx,hz⟩; exact ⟨x,hx.symm,hz⟩
  rw [hk,circleDerivative_graph,weakCircleDerivative_iff_coefficient]
  constructor
  · intro h
    apply zeroFourierEquiv.symm.injective
    apply coefficient_injective 0
    funext n
    rw [circleConstantProjection_coefficient]
    by_cases hn : n=0
    · simp [hn]
    · have hfac : ((n : ℂ)*Complex.I)^m ≠ 0 :=
        pow_ne_zero _ (mul_ne_zero (by exact_mod_cast hn) Complex.I_ne_zero)
      have hz : coefficient 0 (zeroFourierEquiv.symm u) n=0 := by
        have H' : ((n : ℂ)*Complex.I)^m*coefficient 0 (zeroFourierEquiv.symm u) n=0 := by
          simpa [coefficient] using h n
        exact (mul_eq_zero.mp H').resolve_left hfac
      simp [hn,hz]
  · intro h n
    have hc := circleConstantProjection_coefficient u n
    rw [h] at hc
    rw [hc]
    by_cases hn : n=0
    · subst n
      simp [coefficient,hm.ne']
    · simp [hn,coefficient]

theorem smoothConstant_average (c : ℂ) : averageLM (c • smoothFourierMonomial 0)=c := by
  rw [map_smul,averageLM_fourier]
  change c*fourierCoeff (fourier 0 : AddCircle (2*Real.pi) → ℂ) 0=c
  rw [fourierCoeff_fourier]
  simp

theorem smoothConstant_derivative {m : ℕ} (hm : 0 < m) (c : ℂ) :
    smoothDerivative m (c • smoothFourierMonomial 0)=0 := by
  change smoothDerivativeLM m (c • smoothFourierMonomial 0)=0
  rw [map_smul]
  change c • smoothDerivative m (smoothFourierMonomial 0)=0
  rw [monomial_derivative]
  simp [hm.ne']

theorem smoothConstant_inner (c : ℂ) (f : smoothCircle) :
    inner ℂ (zeroFourierEquiv (smoothFourierLM 0 (c • smoothFourierMonomial 0)))
      (zeroFourierEquiv (smoothFourierLM 0 f))=conj c*averageLM f := by
  rw [zeroFourierEquiv.inner_map_map,map_smul,inner_smul_left,monomial_inner_zero,
    smoothFourierLM_coefficient,averageLM_fourier]

theorem smoothDerivative_decomposition {m : ℕ} (hm : 0 < m) (f : smoothCircle) :
    ∃ a b : smoothCircle,smoothDerivative m a=0 ∧ b ∈ (smoothDerivativeLM m).range ∧ a+b=f ∧
      inner ℂ (zeroFourierEquiv (smoothFourierLM 0 a)) (zeroFourierEquiv (smoothFourierLM 0 b))=0 := by
  let a := averageLM f • smoothFourierMonomial 0
  have hb : averageLM (f-a)=0 := by rw [map_sub,smoothConstant_average,sub_self]
  refine ⟨a,f-a,smoothConstant_derivative hm _,?_,?_,?_⟩
  · rw [smoothDerivative_range_eq_average_kernel hm]
    exact hb
  · abel
  · rw [smoothConstant_inner,hb,mul_zero]

end ANNS.CircleSobolev

namespace ANNS.CircleStandard
open CircleSobolev
local instance : Fact (0 < 2*Real.pi) := ⟨circle_period_pos⟩

variable (C : SmoothBundle.CoordinateCover (E := Fin 1 → ℝ) (r := 1) (LineBundle (2*Real.pi)))

theorem familyDerivative_decomposition {m : ℕ} (hm : 0 < m) (s : C.compatible) :
    ∃ a b : C.compatible,a ∈ (familyDerivative C m).ker ∧ b ∈ (familyDerivative C m).range ∧ a+b=s ∧
      inner ℂ (familyL2 C a) (familyL2 C b)=0 := by
  obtain ⟨f,rfl⟩ := (smoothFamilyEquiv C).surjective s
  obtain ⟨a,b,ha,hb,hab,hi⟩ := smoothDerivative_decomposition hm f
  refine ⟨smoothFamily C a,smoothFamily C b,?_,?_,?_,?_⟩
  · change familyDerivative C m (smoothFamily C a)=0
    rw [familyDerivative_smoothFamily,ha]
    exact (smoothFamilyEquiv C).map_zero
  · obtain ⟨g,hg⟩ := hb
    exact ⟨smoothFamily C g,(familyDerivative_smoothFamily C m g).trans (congrArg (smoothFamily C) hg)⟩
  · exact ((smoothFamilyEquiv C).map_add a b).symm.trans (congrArg (smoothFamilyEquiv C) hab)
  · rwa [familyL2_smoothFamily,familyL2_smoothFamily]

end ANNS.CircleStandard
