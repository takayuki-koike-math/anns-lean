module

public import ANNS.ChapterIII.MajorantTests

/-! # ANNS III.2.82. Positivity forces reality on all real tests; splitting complex tests into two real tests. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1350000
set_option synthInstance.maxHeartbeats 210000
namespace ANNS.ChapterIII.Plurisubharmonic.Representation

open Real Metric MeasureTheory Filter Set
open scoped Topology ContDiff Classical

open MeasureTheory MeasureTheory.Measure Metric Function ComplexTangent Bidegree TopologicalSpace CompactlySupportedContinuousMap
open scoped Topology ENNReal ContDiff CompactlySupported ComplexOrder ComplexConjugate

variable {n : ℕ} {Ω : Opens (H n)}

def complexify (Ω : Opens (H n)) : RTest Ω →ₗ[ℝ] Test Ω :=
  (TestFunction.postcompCLM Complex.ofRealCLM).toLinearMap

theorem complexify_eval (ψ : RTest Ω) (x : H n) : complexify Ω ψ x = (ψ x : ℂ) := rfl

theorem complexify_nonneg {ψ : RTest Ω} (h : ∀ x,0 ≤ ψ x) : ∀ x,0 ≤ complexify Ω ψ x :=
  fun x ↦ Complex.nonneg_iff.mpr ⟨h x,rfl⟩

def Nonnegative (L : Test Ω →ₗ[ℂ] ℂ) : Prop :=
  ∀ ψ : RTest Ω, (∀ x,0 ≤ ψ x) → 0 ≤ L (complexify Ω ψ)

def restriction (L : Test Ω →ₗ[ℂ] ℂ) : RTest Ω →ₗ[ℝ] ℝ :=
  Complex.reCLM.toLinearMap.comp ((L.restrictScalars ℝ).comp (complexify Ω))

variable {L : Test Ω →ₗ[ℂ] ℂ}

theorem Nonnegative.real (h : Nonnegative L) (ψ : RTest Ω) :
    L (complexify Ω ψ) = (restriction L ψ : ℂ) := by
  obtain ⟨χ,hχ,he⟩ := majorant (inclusion Ω ψ)
  have h₁ := (Complex.nonneg_iff.mp (h χ hχ)).2
  have h₂ := (Complex.nonneg_iff.mp (h (χ+ψ) ((nonneg_inclusion _).mp (by rwa [map_add])))).2
  rw [map_add,map_add,Complex.add_im,← h₁,zero_add] at h₂
  exact Complex.ext rfl h₂.symm

def partRe (φ : Test Ω) : RTest Ω := TestFunction.postcompCLM Complex.reCLM φ

def partIm (φ : Test Ω) : RTest Ω := TestFunction.postcompCLM Complex.imCLM φ

theorem expand (φ : Test Ω) :
    complexify Ω (partRe φ) + Complex.I • complexify Ω (partIm φ) = φ := by
  ext x : 1
  change ((φ x).re : ℂ) + Complex.I * (φ x).im = φ x
  rw [mul_comm,Complex.re_add_im]

theorem Nonnegative.split (h : Nonnegative L) (φ : Test Ω) :
    L φ = (restriction L (partRe φ) : ℂ) + Complex.I * restriction L (partIm φ) := by
  rw [← h.real,← h.real,← smul_eq_mul,← map_smul,← map_add,expand]

end ANNS.ChapterIII.Plurisubharmonic.Representation
