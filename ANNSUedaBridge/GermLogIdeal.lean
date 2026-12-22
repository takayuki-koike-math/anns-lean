module

public import ANNSUedaBridge.GermLogarithm

/-! # ANNS IV.6.10. Ideals and the leading term of the logarithm. -/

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
namespace AnalyticGerm
variable {x : X} {D : Set X} {f : X → ℂ} {z : ℂ} {U : Opens C}

open Line.InfinitesimalLayer
variable {a : ∀ p : U, Stalk p.val.val}

variable {I : Ideal (Stalk x)} {n : ℕ}

theorem log_mod (a : Stalk x) (h1 : eval x a = 1)
    (h : AnalyticAt ℂ Complex.log (eval x a)) (ha : a-1 ∈ I^(n+1)) :
    post a Complex.log h - (a-1) ∈ I^(n+1+1) := by
  obtain ⟨D,ho,hx,f,hf,rfl⟩ := representative a
  let z := Main.scalarPointGerm D ho f hf x hx
  have eq : post z Complex.log h - (z-1) =
      (z-1)^2 * NormalLog.compose ho hx hf h1 NormalLog.regular :=
    NormalLog.remainder ho hx hf h1
  rw [eq]
  apply Ideal.mul_mem_right
  apply Ideal.pow_le_pow_right (by omega : n+1+1 ≤ n+1+(n+1))
  rw [pow_add,pow_two]
  exact Ideal.mul_mem_mul ha ha

theorem logarithm_mod {u : Star x} (hu : Based u) (ha : u.toMul.val - 1 ∈ I^(n+1)) :
    logarithm u hu - constant x normalization * (u.toMul.val-1) ∈ I^(n+1+1) := by
  rw [logarithm,← mul_sub]
  exact Ideal.mul_mem_left _ _ (log_mod _ hu _ ha)

theorem logarithm_mem {u : Star x} (hu : Based u) (ha : u.toMul.val - 1 ∈ I^(n+1)) :
    logarithm u hu ∈ I^(n+1) := by
  have h := (I^(n+1)).add_mem
    (Ideal.pow_le_pow_right (Nat.le_succ _) (logarithm_mod hu ha))
    (Ideal.mul_mem_left _ (constant x normalization) ha)
  rwa [sub_add_cancel] at h

end AnalyticGerm

end
end ANNS.ChapterIV.SmoothCurve
