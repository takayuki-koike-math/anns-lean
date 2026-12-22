module

public import ANNSUedaBridge.GermLogIdeal
public import ANNSUedaBridge.FormalJetMap

/-! # ANNS IV.6.10. Exponential congruences for arbitrary powers. -/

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

theorem exp_remainder (a : Stalk x) :
    exp a - 1 = a * post a (dslope Complex.exp 0) (analyticAt_cexp.dslope 0) := by
  obtain ⟨D,ho,hx,f,hf,rfl⟩ := representative a
  apply Subtype.ext
  apply Filter.Germ.coe_eq.mpr
  change ∀ᶠ y in 𝓝ˢ ({x} : Set X), Complex.exp (f y) - 1 =
    f y * dslope Complex.exp 0 (f y)
  filter_upwards with y
  simpa only [sub_zero,smul_eq_mul,Complex.exp_zero] using
    (sub_smul_dslope Complex.exp 0 (f y)).symm

theorem exponential_mem {I : Ideal (Stalk x)} {a : Stalk x} (ha : a ∈ I) :
    (exponential x a).toMul.val - 1 ∈ I := by
  rw [exp_val,exp_remainder]
  exact Ideal.mul_mem_right _ _ (Ideal.mul_mem_left _ _ ha)

theorem exponential_quotient {I : Ideal (Stalk x)} {a : Stalk x} (ha : a ∈ I) :
    Ideal.Quotient.mk I (exponential x a).toMul.val = 1 :=
  (Ideal.Quotient.eq.mpr (exponential_mem ha)).trans (map_one _)

theorem exponential_jet {p : C} {n : ℕ} {a : Stalk p.val}
    (ha : a ∈ ideal C p.val ^ (n+1)) :
    FormalCoefficient.jet p n (exponential p.val a) = 0 :=
  Additive.toMul.injective (Units.ext (exponential_quotient ha))

end AnalyticGerm

end
end ANNS.ChapterIV.SmoothCurve
