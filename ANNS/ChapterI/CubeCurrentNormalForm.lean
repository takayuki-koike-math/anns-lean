module

public import ANNS.ChapterI.CubeCurrentPrimitives

/-! # The remaining top test-degree class for cube currents

The coefficient is evaluation on the actual normalized compact Thom form.
The representative is the continuous iterated-integral current. A constructed
boundary accounts for their difference, with no LF duality principle assumed.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 200000
open Set Function TopologicalSpace
open scoped ContDiff Distributions

namespace ANNS.CompactCube
open CompactCylinder ExteriorDerivative

def pointIntegral : Tests (Model 0) ℂ 0 (domain 0) →L[ℂ] ℂ where
  toFun η := η 0 Fin.elim0
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  cont := (ContinuousAlternatingMap.uniformContinuous_eval_const Fin.elim0).continuous.comp
    (show Continuous (fun η : Tests (Model 0) ℂ 0 (domain 0) ↦ η 0) from continuous_eval_const 0)

def integralCLM : (n : ℕ) → Tests (Model n) ℂ n (domain n) →L[ℂ] ℂ
  | 0 => pointIntegral
  | n+1 => (integralCLM n).comp (integrateCLM (domain n))

def constantCurrent (n : ℕ) (c : ℂ) : Current ℂ n n := c • integralCLM n

theorem constantCurrent_zero (n : ℕ) : constantCurrent n 0=0 := by
  apply ContinuousLinearMap.ext
  intro η
  change (0 : ℂ)*integralCLM n η=0
  exact zero_mul _

theorem integralCLM_topTest : ∀ (n : ℕ) (c : ℂ),integralCLM n (topTest ℂ n c)=c
  | 0,c => rfl
  | n+1,c => by
    change integralCLM n (integrate (domain n) (thom (domain n) unitKernel (topTest ℂ n c)))=c
    rw [integrate_thom (domain n) unitKernel unitKernel_mass,integralCLM_topTest]

theorem constantCurrent_topTest (n : ℕ) (c : ℂ) : constantCurrent n c (topTest ℂ n 1)=c := by
  change c * integralCLM n (topTest ℂ n 1)=c
  rw [integralCLM_topTest,mul_one]

theorem top_current_normal_form : ∀ (n : ℕ) (T : Current ℂ n n),CurrentClosed ℂ n n T →
    ∃ S : Current ℂ n (n+1),currentBoundary ℂ n n S=T-constantCurrent n (T (topTest ℂ n 1))
  | 0,T,_ => by
    refine ⟨0,?_⟩
    rw [map_zero]
    apply ContinuousLinearMap.ext
    intro η
    have hη : η=(η 0 Fin.elim0) • topTest ℂ 0 1 := by
      apply ZeroDimensionalForms.zero_test_ext
      change η 0 Fin.elim0=(η 0 Fin.elim0) * 1
      rw [mul_one]
    change (0 : ℂ)=T η-T (topTest ℂ 0 1)*η 0 Fin.elim0
    have he := congrArg T hη
    rw [map_smul] at he
    rw [he]
    change 0=η 0 Fin.elim0*T (topTest ℂ 0 1)-T (topTest ℂ 0 1)*η 0 Fin.elim0
    ring
  | n+1,T,hT => by
    have hclosed : CurrentClosed ℂ n n (dualThom (domain n) unitKernel T) := by
      cases n with
      | zero => trivial
      | succ n => exact dualThom_closed (domain (n+1)) unitKernel T hT
    obtain ⟨S,hS⟩ := top_current_normal_form n (dualThom (domain n) unitKernel T) hclosed
    refine ⟨dualHomotopy (domain n) unitKernel unitKernel_mass T-dualIntegrate (domain n) S,?_⟩
    have hH := dual_homotopy_formula (domain n) unitKernel unitKernel_mass T
    change Distribution.extend (testD (ℝ × Model n) ℂ n (cylinder (domain n))) T=0 at hT
    rw [hT,map_zero,add_zero] at hH
    rw [map_sub]
    change Distribution.extend (testD (ℝ × Model n) ℂ (n+1) (cylinder (domain n)))
        (dualHomotopy (domain n) unitKernel unitKernel_mass T)-
      Distribution.extend (testD (ℝ × Model n) ℂ (n+1) (cylinder (domain n)))
        (dualIntegrate (domain n) S)=_
    rw [hH,dualIntegrate_d]
    change Distribution.extend (testD (Model n) ℂ n (domain n)) S=
      dualThom (domain n) unitKernel T-
        constantCurrent n (dualThom (domain n) unitKernel T (topTest ℂ n 1)) at hS
    rw [hS,map_sub]
    have he : dualIntegrate (domain n)
        (constantCurrent n (dualThom (domain n) unitKernel T (topTest ℂ n 1)))=
        constantCurrent (n+1) (T (topTest ℂ (n+1) 1)) := rfl
    rw [he]
    module

theorem top_current_exact_iff (n : ℕ) (T : Current ℂ n n) (hT : CurrentClosed ℂ n n T) :
    (∃ S : Current ℂ n (n+1),currentBoundary ℂ n n S=T) ↔ T (topTest ℂ n 1)=0 := by
  constructor
  · rintro ⟨S,rfl⟩
    change S (testD (Model n) ℂ n (domain n) (topTest ℂ n 1))=0
    rw [show testD (Model n) ℂ n (domain n) (topTest ℂ n 1)=0 from topTest_closed ℂ n 1,map_zero]
  · intro h
    obtain ⟨S,hS⟩ := top_current_normal_form n T hT
    refine ⟨S,?_⟩
    simpa only [h,constantCurrent_zero,sub_zero] using hS

theorem integralCLM_d : ∀ (n : ℕ) (η : Tests (Model (n+1)) ℂ n (domain (n+1))),
    integralCLM (n+1) (testD (Model (n+1)) ℂ n (domain (n+1)) η)=0
  | 0,η => by
    change pointIntegral (integrate (domain 0) (testD (ℝ × Model 0) ℂ 0 (cylinder (domain 0)) η))=0
    rw [integrate_d_zero,map_zero]
  | n+1,η => by
    change integralCLM (n+1)
      (integrate (domain (n+1)) (testD (ℝ × Model (n+1)) ℂ (n+1) (cylinder (domain (n+1))) η))=0
    rw [eq_neg_of_add_eq_zero_left (integrate_d_add_d_integrate (domain (n+1)) η),map_neg,
      integralCLM_d n,neg_zero]

theorem constantCurrent_closed (n : ℕ) (c : ℂ) : CurrentClosed ℂ n n (constantCurrent n c) := by
  cases n with
  | zero => trivial
  | succ n =>
    apply ContinuousLinearMap.ext
    intro η
    change c * integralCLM (n+1) (testD (Model (n+1)) ℂ n (domain (n+1)) η)=0
    rw [integralCLM_d,mul_zero]

end ANNS.CompactCube

