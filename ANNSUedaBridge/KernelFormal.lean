module

public import ANNSUedaBridge.KernelRigidity

/-! # ANNS IV.6.12. All finite inverse images give one cohomology class. -/

@[expose] public section
open Set Filter Function CategoryTheory
open scoped Topology Manifold ContDiff
open Ueda Ueda.Geometry Ueda.Formal TopologicalSpace
namespace ANNS.ChapterIV.SmoothCurve
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 240000
set_option maxRecDepth 4820
variable {X : Type} [TopologicalSpace X] [ChartedSpace (ℂ × ℂ) X]
  [IsManifold 𝓘(ℂ, ℂ × ℂ) ∞ X] {C : Set X} {p : X}


open ANNS.ChapterIV.GermCohomology
open Line.InfinitesimalLayer AnalyticGerm FormalCoefficient
set_option maxHeartbeats 180000
set_option Elab.async false
namespace Logarithmic
variable {m n : ℕ} {U : Opens C} {a : ∀ p : U, Stalk p.val.val} {I : Type} {T : I → Opens C}

variable {p : C}

open AnalyticPicard

open Line.GlobalJet

variable [T2Space X] (hc : IsCompact C)

open scoped Line.GlobalJet
variable (hf : ∀ n,FiniteDimensional ℂ (Space C n))
include hc hf

theorem exp_formal (L : Picard C) :
    L ∈ (rho C).ker ↔
      ∃ x : (convergent C).HOne,x ∈ Kfor C ∧ Exp hc (Multiplicative.ofAdd x) = L := by
  rw [rho_formal hf L]
  constructor
  · intro h
    obtain ⟨x,hx,ex⟩ := (exp_kernel hc 0 L).mp (h 0)
    refine ⟨x,(mem_Kfor x).mpr ?_,ex⟩
    intro n
    obtain ⟨y,hy,ey⟩ := (exp_kernel hc n L).mp (h n)
    have r : restriction C n y = 0 := hy
    have e := unique_exp hc (rigid_of_finite (hf 0)) (n := 0) (x := x) (y := y) hx
      (lower_restriction y (Nat.zero_le n) r) (ex.trans ey.symm)
    exact e.symm ▸ r
  rintro ⟨x,hx,ex⟩ n
  exact (exp_kernel hc n L).mpr ⟨x,(mem_Kfor x).mp hx n,ex⟩

omit hf in
theorem exp_injective_formal (hr : Rigid C) (x : (convergent C).HOne)
    (hx : x ∈ Kfor C) (he : Exp hc (Multiplicative.ofAdd x) = 1) : x = 0 :=
  exp_kernel_injective hc hr 0 x ((mem_Kfor x).mp hx 0) he

end Logarithmic

end
end ANNS.ChapterIV.SmoothCurve
