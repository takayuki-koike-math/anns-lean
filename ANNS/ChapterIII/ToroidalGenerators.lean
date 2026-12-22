module

public import ANNS.ChapterIII.ToroidalFactor

/-! # ANNS III.2.202. Testing a factor on the three generators of the period lattice -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1700000
set_option synthInstance.maxHeartbeats 250000
set_option maxRecDepth 5800
set_option backward.defeqAttrib.useBackward true

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open Set Filter Function Metric ANNS Topology
open scoped Topology Classical Real
namespace ANNS.ChapterIII.Kazama.Toroidal

open Suspension
open Pluriharmonic.Punctured (τ τ_ne_zero branch branch_analytic branch_exp)

variable {a : ℂ} {θ : ℝ} {x y : E} {f g : E → ℂ}

variable {Γ : Type} [AddCommGroup Γ] {p : Γ →+ E}

namespace Factor
variable (F : Factor p)

theorem theta_add {k l : Γ} (hk : ThetaTerm (F.value k)) (hl : ThetaTerm (F.value l)) :
    ThetaTerm (F.value (k+l)) := by
  obtain ⟨K,b,h⟩ := hk
  obtain ⟨L,c,e⟩ := hl
  refine ⟨K+L,K (p l)+b+c,fun x => ?_⟩
  rw [F.add,h,e,← Complex.exp_add,map_add,add_apply]
  congr 1
  abel

theorem theta_zsmul {k : Γ} (hk : ThetaTerm (F.value k)) (n : ℤ) :
    ThetaTerm (F.value (n • k)) := by
  induction n using by_step with
  | p =>
    rw [zero_smul]
    exact ⟨0,0,fun x => by simp⟩
  | e m =>
    rw [add_smul,one_smul,add_comm]
    refine ⟨fun h => ?_,F.theta_add hk⟩
    obtain ⟨K,b,h⟩ := h
    obtain ⟨L,c,e⟩ := hk
    refine ⟨K-L,b-c-L (p (m • k)),fun x => ?_⟩
    apply mul_left_cancel₀ ((F.hol k).2 (x+p (m • k)))
    rw [← F.add,h,e,← Complex.exp_add,map_add,sub_apply]
    congr 1
    abel

end Factor

abbrev e₁ := v (1,0)
abbrev e₂ := v (0,1)
abbrev e₃ := r 1

theorem basis_sum (k : Lattice) : k = (k.1.1 • e₁ + k.1.2 • e₂) + k.2 • e₃ := by
  simp [e₁,e₂,e₃,v,r,Prod.smul_mk,Prod.mk_add_mk]

theorem Factor.theta_of_basis {p : Lattice →+ E} (F : Factor p)
    (h₁ : ThetaTerm (F.value e₁)) (h₂ : ThetaTerm (F.value e₂))
    (h₃ : ThetaTerm (F.value e₃)) : F.IsTheta := by
  intro k
  rw [basis_sum k]
  exact F.theta_add (F.theta_add (F.theta_zsmul h₁ _) (F.theta_zsmul h₂ _)) (F.theta_zsmul h₃ _)

abbrev p₁ : E := per (1,0)
abbrev p₂ : E := per (0,1)

theorem coordinate₁ : p₁ = (τ,0) := by
  change ((↑(1:ℤ):ℂ)*τ,(↑(0:ℤ):ℂ)*τ) = _
  simp

theorem coordinate₂ : p₂ = (0,τ) := by
  change ((↑(0:ℤ):ℂ)*τ,(↑(1:ℤ):ℂ)*τ) = _
  simp

def interpolate (b c : ℂ) : Lin :=
  (b / τ) • ContinuousLinearMap.fst ℂ ℂ ℂ + (c / τ) • ContinuousLinearMap.snd ℂ ℂ ℂ

@[simp] theorem interpolate₁ (b c : ℂ) : interpolate b c p₁ = b := by
  rw [coordinate₁]; simp [interpolate,div_mul_cancel₀ _ τ_ne_zero]

@[simp] theorem interpolate₂ (b c : ℂ) : interpolate b c p₂ = c := by
  rw [coordinate₂]; simp [interpolate,div_mul_cancel₀ _ τ_ne_zero]

end ANNS.ChapterIII.Kazama.Toroidal
