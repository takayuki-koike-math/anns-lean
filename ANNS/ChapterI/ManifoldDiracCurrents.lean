module

public import ANNS.ChapterI.SmoothSingularZeroIntegral
public import ANNS.ChapterI.SmoothSingularChains
public import ANNS.ChapterI.ManifoldZeroCohomology
public import ANNS.ChapterI.ManifoldExteriorCoverChanges

/-! # Actual point masses and the current of a smooth curve

Point masses act by evaluation on the original smooth zero-forms. The
boundary of the literal integral on a smooth curve is the difference
of its endpoint point masses, with ANNS's geometric current sign.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 200000
open Bundle Set MeasureTheory
open scoped ContDiff Manifold BigOperators

namespace ANNS.ManifoldDirac
open ManifoldSimplexCurrents ManifoldExteriorDerivative

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
    (A : SmoothBundle.AdaptedCenters (E := E) (Fin 1 → ℂ) (Trivial M (Fin 1 → ℂ)))

local instance diracModelGroup (p : ℕ) : NormedAddCommGroup (DualFormBundle.Model (E := E) (Fin 1 → ℂ) (Fin p)) := inferInstance
local instance diracModelComplex (p : ℕ) : NormedSpace ℂ (DualFormBundle.Model (E := E) (Fin 1 → ℂ) (Fin p)) := inferInstance
local instance diracModelReal (p : ℕ) : NormedSpace ℝ (DualFormBundle.Model (E := E) (Fin 1 → ℂ) (Fin p)) := inferInstance
local instance diracFiberGroup (p : ℕ) : ∀ x,AddCommGroup (DualFormBundle.Fiber (E := E) (Trivial M (Fin 1 → ℂ)) (Fin p) x) := fun _ ↦ inferInstance

def dirac (x : M) : StrongDual ℂ (ManifoldDeRham.Space A 0) :=
  ManifoldFormMaps.scalarEvaluation A x (fun i : Fin 0 ↦ i.elim0)

theorem dirac_apply (x : M) (α : ManifoldDeRham.Space A 0) :
    dirac A x α=ManifoldZeroCohomology.value A α x := rfl

theorem current_zero (σ : SmoothSingular.Simplex E M 0) (α : ManifoldDeRham.Space A 0) :
    SmoothSingular.current A σ α=dirac A (σ.val SimplexCurrents.zeroPoint) α := by
  rw [SmoothSingular.current,current_apply,SimplexCurrents.zero_simplex_integral]
  calc
    _=ManifoldZeroCohomology.value A α ((SmoothSingular.extension σ).map default) :=
      congrArg (scalarForm A α ((SmoothSingular.extension σ).map default)) (Subsingleton.elim _ _)
    _=_ := congrArg (ManifoldZeroCohomology.value A α) (SmoothSingular.extension_apply σ SimplexCurrents.zeroPoint)

def curveSimplex (γ : ℝ → M) (hγ : ContMDiff 𝓘(ℝ,ℝ) 𝓘(ℝ,E) ∞ γ) : NearSimplex E M 1 where
  map x := γ (x 0)
  neighborhood := univ
  isOpen := isOpen_univ
  contains := subset_univ _
  smooth := hγ.comp_contMDiffOn
    ((show ContDiff ℝ ∞ (fun x : Fin 1 → ℝ ↦ x 0) from by fun_prop).contMDiff.contMDiffOn)

def curveCurrent (γ : ℝ → M) (hγ : ContMDiff 𝓘(ℝ,ℝ) 𝓘(ℝ,E) ∞ γ) :
    StrongDual ℂ (ManifoldDeRham.Space A 1) := current A (curveSimplex γ hγ)

omit [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ,E) ∞ M] in
theorem curve_face_zero (γ : ℝ → M) (hγ : ContMDiff 𝓘(ℝ,ℝ) 𝓘(ℝ,E) ∞ γ) :
    (SmoothSingular.face (SmoothSingular.ofNear (curveSimplex γ hγ)) 0).val SimplexCurrents.zeroPoint=γ 1 := by
  change γ (SimplexCurrents.face 0 0 default 0)=γ 1
  congr 1
  simp [SimplexCurrents.face,SimplexCurrents.slantedFace,SimplexCurrents.height]

omit [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ,E) ∞ M] in
theorem curve_face_one (γ : ℝ → M) (hγ : ContMDiff 𝓘(ℝ,ℝ) 𝓘(ℝ,E) ∞ γ) :
    (SmoothSingular.face (SmoothSingular.ofNear (curveSimplex γ hγ)) 1).val SimplexCurrents.zeroPoint=γ 0 := by
  change γ (SimplexCurrents.face 0 1 default 0)=γ 0
  rfl

theorem curveCurrent_boundary (γ : ℝ → M) (hγ : ContMDiff 𝓘(ℝ,ℝ) 𝓘(ℝ,E) ∞ γ) :
    compactCurrentD (p := 0) A 1 (curveCurrent A γ hγ)=dirac A (γ 1)-dirac A (γ 0) := by
  apply ContinuousLinearMap.ext
  intro α
  rw [compactCurrentD_apply]
  norm_num only [show (1 : ℕ)+1=2 from rfl,neg_one_sq,one_mul]
  change current A (curveSimplex γ hγ) (smoothDCLM A α)=_
  rw [← SmoothSingular.current_ofNear,SmoothSingular.stokes,Fin.sum_univ_two,
    current_zero,current_zero,curve_face_zero,curve_face_one]
  simp only [Fin.val_zero,Fin.val_one,pow_zero,pow_one,one_zsmul,neg_one_zsmul,sub_apply]
  rfl

def pointMassSum {J : Type*} [Fintype J] (x : J → M) (a : J → ℂ) :
    StrongDual ℂ (ManifoldDeRham.Space A 0) := ∑ j,a j • dirac A (x j)

theorem pointMassSum_constant {J : Type*} [Fintype J] (x : J → M) (a : J → ℂ) (z : ℂ) :
    pointMassSum A x a (ManifoldZeroCohomology.constantForm A z)=(∑ j,a j)*z := by
  simp only [pointMassSum,sum_apply,smul_apply,dirac_apply,ManifoldZeroCohomology.value_constantForm,
    smul_eq_mul,Finset.sum_mul]

theorem total_charge_necessary {J : Type*} [Fintype J] (x : J → M) (a : J → ℂ)
    (T : StrongDual ℂ (ManifoldDeRham.Space A 1))
    (hT : compactCurrentD (p := 0) A 1 T=pointMassSum A x a) : (∑ j,a j)=0 := by
  have h := congrArg (fun L : StrongDual ℂ (ManifoldDeRham.Space A 0) ↦
    L (ManifoldZeroCohomology.constantForm A 1)) hT
  rw [compactCurrentD_apply,pointMassSum_constant,mul_one] at h
  have hd : smoothDCLM A (ManifoldZeroCohomology.constantForm A 1)=0 := ManifoldZeroCohomology.d_constantForm A 1
  rw [hd,map_zero,mul_zero] at h
  exact h.symm

end ANNS.ManifoldDirac
