module

public import ANNS.ChapterI.PuncturedPeriodExactness
public import ANNS.ChapterI.OpenScalarPrimitives
public import ANNS.ChapterI.PoincareStarDomain

/-! # The circle-period map on the actual punctured-plane de Rham quotient

Its kernel is proved equal to the actual range of exterior differentiation.
The angular form has period 2 pi, giving surjectivity and a linear equivalence
H^1_dR(C*) = C. This finishes the basis assertion in Mini-Exercise I.8.48(iii).
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
open Set Function TopologicalSpace MeasureTheory ContinuousAlternatingMap
open scoped ContDiff

namespace ANNS.PuncturedDeRham
open OpenEuclideanForms AngularForm

def domain : Opens ℂ := ⟨{z : ℂ | z ≠ 0},isOpen_ne⟩

abbrev Forms (p : ℕ) := Space (F := ℂ) domain p
abbrev Cycles := (d (F := ℂ) (p := 1) domain).ker

local instance : AddCommGroup Cycles := (d (F := ℂ) (p := 1) domain).ker.addCommGroup
local instance : Module ℂ Cycles := (d (F := ℂ) (p := 1) domain).ker.module

def periodLM : Forms 1 →ₗ[ℂ] ℂ where
  toFun η := period (η : ℂ → _)
  map_add' η ζ := by
    change (∫ t in (0 : ℝ)..1,η (circle t) (fun _ ↦ circle t*turn)+
      ζ (circle t) (fun _ ↦ circle t*turn))=_
    exact intervalIntegral.integral_add
      ((period_integrand_continuous (smooth domain η)).intervalIntegrable 0 1)
      ((period_integrand_continuous (smooth domain ζ)).intervalIntegrable 0 1)
  map_smul' c η := by
    change (∫ t in (0 : ℝ)..1,c • η (circle t) (fun _ ↦ circle t*turn))=c • _
    exact intervalIntegral.integral_smul c _

def periodCycles : Cycles →ₗ[ℂ] ℂ := periodLM.comp (d (F := ℂ) (p := 1) domain).ker.subtype

theorem period_d (f : Forms 0) : periodLM (d domain f)=0 := by
  apply exact_period_zero (smooth domain (d domain f))
    (f := zeroCoefficient domain f)
  · intro z hz
    exact ((zeroCoefficient_smooth domain f).contDiffAt
      (domain.isOpen.mem_nhds hz)).differentiableAt (by simp)
  · intro z hz v
    exact (d_zeroCoefficient domain f hz v).symm

theorem boundaries_eq_period_kernel :
    (boundary (F := ℂ) (p := 0) domain).range=periodCycles.ker := by
  ext η
  constructor
  · rintro ⟨f,rfl⟩
    exact period_d f
  · intro hp
    change period (η.val : ℂ → _)=0 at hp
    have hs := smooth domain η.val
    have hc : ∀ z,z ≠ 0 → extDeriv (η.val : ℂ → _) z=0 :=
      fun _ hz ↦ closed_on domain η.property hz
    let f := descendedPrimitive (η.val : ℂ → _)
    have hf : ContDiffOn ℝ ∞ f domain := descendedPrimitive_smooth hs hc hp
    refine ⟨functionForm domain f hf,?_⟩
    apply Subtype.ext
    apply ext_of_eqOn domain
    intro z hz
    apply ContinuousAlternatingMap.ext
    intro v
    have hv : v=fun _ ↦ v 0 := funext (fun i ↦ congrArg v (by apply Fin.ext; omega))
    rw [hv]
    exact (d_functionForm domain f hf hz (v 0)).trans (descendedPrimitive_fderiv hs hc hp hz (v 0))

def angularForm : Forms 1 := pack domain omega omega_smooth

theorem angular_closed : d domain angularForm=0 := by
  apply ext_of_eqOn domain
  intro z hz
  rw [d_apply_mem domain _ hz]
  change extDeriv (pack domain omega omega_smooth : ℂ → _) z=0
  rw [(pack_eventuallyEq domain omega omega_smooth hz).extDeriv_eq]
  exact omega_closed hz

def angularCycle : Cycles := ⟨angularForm,angular_closed⟩

theorem angular_period : periodCycles angularCycle=(2*Real.pi : ℂ) := by
  change period (angularForm : ℂ → _)=_
  rw [period_eq_integral]
  calc
    _ = ∫ t in (0 : ℝ)..1,omega (circle t) (fun _ ↦ deriv circle t) := by
      apply intervalIntegral.integral_congr
      intro t _
      change angularForm (circle t) (fun _ ↦ deriv circle t)=omega (circle t) (fun _ ↦ deriv circle t)
      rw [show angularForm (circle t)=omega (circle t) from
        pack_apply_mem domain omega omega_smooth (circle_ne_zero t)]
    _ = _ := circle_integral

theorem periodCycles_surjective : Surjective periodCycles := by
  intro c
  refine ⟨(c/(2*Real.pi : ℂ)) • angularCycle,?_⟩
  rw [map_smul,angular_period,smul_eq_mul,div_mul_cancel₀]
  exact mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)

def periodCohomology :=
  (boundary (F := ℂ) (p := 0) domain).range.liftQ periodCycles
    (show (boundary (F := ℂ) (p := 0) domain).range ≤ periodCycles.ker from boundaries_eq_period_kernel.le)

theorem periodCohomology_bijective : Bijective periodCohomology := by
  constructor
  · apply LinearMap.ker_eq_bot.mp
    exact Submodule.ker_liftQ_eq_bot' _ periodCycles boundaries_eq_period_kernel
  · intro c
    obtain ⟨η,hη⟩ := periodCycles_surjective c
    exact ⟨Submodule.Quotient.mk η,hη⟩

def firstCohomologyEquiv : PositiveCohomology (F := ℂ) domain 0 ≃ₗ[ℂ] ℂ :=
  LinearEquiv.ofBijective periodCohomology periodCohomology_bijective

theorem firstCohomologyEquiv_angular :
    firstCohomologyEquiv (Submodule.Quotient.mk angularCycle)=(2*Real.pi : ℂ) := angular_period

end ANNS.PuncturedDeRham
