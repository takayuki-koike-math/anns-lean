module

public import ANNS.ChapterI.CylinderHomotopyOperator

/-! # I.8.46: fiber integration on actual compactly supported test forms

The operator integrates contraction with the time vector over (0,1).
Its support is contained in the projection of the original compact support.
The anticommutation with the exterior derivative follows from the proved
cylinder identity; vanishing of both endpoint terms is proved from support.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
open Function Set TopologicalSpace MeasureTheory
open scoped ContDiff Distributions

namespace ANNS.CompactCylinder
open FormHomotopy ExteriorDerivative

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace ℂ F] [IsScalarTower ℝ ℂ F]
    [CompleteSpace F] {p : ℕ}

def cylinder (U : Opens E) : Opens (ℝ × E) := ⟨Ioo 0 1 ×ˢ U,isOpen_Ioo.prod U.isOpen⟩

omit [NormedSpace ℂ F] [IsScalarTower ℝ ℂ F] [CompleteSpace F] in
theorem integral_support {η : (ℝ × E) → (ℝ × E) [⋀^Fin (p+1)]→L[ℝ] F}
    (hη : HasCompactSupport η) (a b : ℝ) :
    tsupport (cylinderIntegral η a b) ⊆ Prod.snd '' tsupport η := by
  apply closure_minimal _ (hη.image continuous_snd).isClosed
  intro x hx
  by_contra hn
  have hz (t : ℝ) : η (t,x)=0 := by
    apply image_eq_zero_of_notMem_tsupport
    intro ht
    exact hn ⟨(t,x),ht,rfl⟩
  apply hx
  change (∫ t in a..b,timeContraction (η (t,x)))=0
  simp [hz]

def integrate (U : Opens E) (η : Tests (ℝ × E) F (p+1) (cylinder U)) : Tests E F p U :=
  ⟨cylinderIntegral (η : (ℝ × E) → _) 0 1,
   contDiffOn_univ.mp (cylinderIntegral_smooth isOpen_univ η.contDiff.contDiffOn (subset_univ _)),
   (η.hasCompactSupport.image continuous_snd).of_isClosed_subset (isClosed_tsupport _)
     (integral_support η.hasCompactSupport 0 1),
   fun x hx ↦ by
     obtain ⟨z,hz,rfl⟩ := integral_support η.hasCompactSupport 0 1 hx
     exact (η.tsupport_subset hz).2⟩

omit [NormedSpace ℂ F] [IsScalarTower ℝ ℂ F] [CompleteSpace F] in
theorem integrate_apply (U : Opens E) (η : Tests (ℝ × E) F (p+1) (cylinder U)) (x : E) :
    integrate U η x=∫ t in (0 : ℝ)..1,timeContraction (η (t,x)) := rfl

omit [NormedSpace ℂ F] [IsScalarTower ℝ ℂ F] [CompleteSpace F] in
theorem endpoint_zero (U : Opens E) (η : Tests (ℝ × E) F p (cylinder U)) (x : E) :
    η (0,x)=0 ∧ η (1,x)=0 := by
  constructor
  · apply η.zero_on_compl
    simp [cylinder]
  · apply η.zero_on_compl
    simp [cylinder]

theorem integrate_d_add_d_integrate (U : Opens E)
    (η : Tests (ℝ × E) F (p+1) (cylinder U)) :
    integrate U (testD (ℝ × E) F (p+1) (cylinder U) η)+
      testD E F p U (integrate U η)=0 := by
  apply TestFunction.ext
  intro x
  have hd : (testD (ℝ × E) F (p+1) (cylinder U) η : (ℝ × E) → _)=
      extDeriv (η : (ℝ × E) → _) := funext (testD_apply _ _ _ _ η)
  change cylinderIntegral (testD (ℝ × E) F (p+1) (cylinder U) η : (ℝ × E) → _) 0 1 x+
    testD E F p U (integrate U η) x=0
  rw [hd,testD_apply]
  change cylinderIntegral (extDeriv (η : (ℝ × E) → _)) 0 1 x+
    extDeriv (cylinderIntegral (η : (ℝ × E) → _) 0 1) x=0
  rw [cylinder_homotopy isOpen_univ isOpen_univ η.contDiff.contDiffOn
    (subset_univ _) (mem_univ x)]
  rw [(endpoint_zero U η x).1,(endpoint_zero U η x).2,map_zero,sub_self]

end ANNS.CompactCylinder
