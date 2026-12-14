module

public import ANNS.ChapterI.CubeCoefficientOperators

/-! # Arbitrary-coefficient normal form for LF currents on the cube

The surviving coefficient is a genuine continuous functional on F. The
proof constructs a current primitive of the difference, by the continuous
cylinder homotopy; it does not assume a duality theorem for LF spaces.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 200000
open Set Function TopologicalSpace
open scoped ContDiff Distributions

namespace ANNS.CompactCube.Coefficients
open CompactCylinder ExteriorDerivative

variable (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace ℂ F]
    [IsScalarTower ℝ ℂ F] [CompleteSpace F]

theorem top_current_normal_form : ∀ (n : ℕ) (T : Current F n n),CurrentClosed F n n T →
    ∃ S : Current F n (n+1),currentBoundary F n n S=T-constantCurrent F n (coefficient F n T)
  | 0,T,_ => by
    refine ⟨0,?_⟩
    rw [map_zero]
    apply ContinuousLinearMap.ext
    intro η
    have hη : topTestCLM F 0 (η 0 Fin.elim0)=η := ZeroDimensionalForms.zero_test_ext rfl
    change (0 : ℂ)=T η-T (topTestCLM F 0 (η 0 Fin.elim0))
    rw [hη,sub_self]
  | n+1,T,hT => by
    have hclosed : CurrentClosed F n n (dualThom (domain n) unitKernel T) := by
      cases n with
      | zero => trivial
      | succ n => exact dualThom_closed (domain (n+1)) unitKernel T hT
    obtain ⟨S,hS⟩ := top_current_normal_form n (dualThom (domain n) unitKernel T) hclosed
    refine ⟨dualHomotopy (domain n) unitKernel unitKernel_mass T-dualIntegrate (domain n) S,?_⟩
    have hH := dual_homotopy_formula (domain n) unitKernel unitKernel_mass T
    change Distribution.extend (testD (ℝ × Model n) F n (cylinder (domain n))) T=0 at hT
    rw [hT,map_zero,add_zero] at hH
    rw [map_sub]
    change Distribution.extend (testD (ℝ × Model n) F (n+1) (cylinder (domain n)))
        (dualHomotopy (domain n) unitKernel unitKernel_mass T)-
      Distribution.extend (testD (ℝ × Model n) F (n+1) (cylinder (domain n)))
        (dualIntegrate (domain n) S)=_
    rw [hH,dualIntegrate_d]
    change Distribution.extend (testD (Model n) F n (domain n)) S=
      dualThom (domain n) unitKernel T-
        constantCurrent F n (coefficient F n (dualThom (domain n) unitKernel T)) at hS
    rw [hS,map_sub]
    have he : dualIntegrate (domain n)
        (constantCurrent F n (coefficient F n (dualThom (domain n) unitKernel T)))=
        constantCurrent F (n+1) (coefficient F (n+1) T) := rfl
    rw [he]
    module

theorem coefficient_boundary (n : ℕ) (S : Current F n (n+1)) :
    coefficient F n (currentBoundary F n n S)=0 := by
  apply ContinuousLinearMap.ext
  intro z
  rw [coefficient_apply]
  change S (testD (Model n) F n (domain n) (topTest F n z))=0
  rw [show testD (Model n) F n (domain n) (topTest F n z)=0 from topTest_closed F n z,map_zero]

theorem top_current_exact_iff (n : ℕ) (T : Current F n n) (hT : CurrentClosed F n n T) :
    (∃ S : Current F n (n+1),currentBoundary F n n S=T) ↔ coefficient F n T=0 := by
  constructor
  · rintro ⟨S,rfl⟩
    exact coefficient_boundary F n S
  · intro h
    obtain ⟨S,hS⟩ := top_current_normal_form F n T hT
    refine ⟨S,?_⟩
    simpa only [h,map_zero,sub_zero] using hS

end ANNS.CompactCube.Coefficients
