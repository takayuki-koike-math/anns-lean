module

public import ANNSUedaBridge.KernelFormal

/-! # ANNS IV.6.12. Formal exponentiation and the line bundle principle. -/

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

/-- Formula (307) for a compact center whose jet spaces have finite-dimensional H⁰. -/
def formula_307 : Multiplicative (Kfor C) ≃* (rho C).ker :=
  subgroupIso _ _ (Exp hc) (exp_formal hc hf) (exp_injective_formal hc (rigid_of_finite (hf 0)))

theorem formula_307_apply (x : Multiplicative (Kfor C)) :
    (formula_307 hc hf x).val = Exp hc (Multiplicative.ofAdd x.toAdd.val) :=
  subgroupIso_apply _ _ (Exp hc) (exp_formal hc hf)
    (exp_injective_formal hc (rigid_of_finite (hf 0))) x

/-- The formal principle for line bundles is equivalent to additive separation. -/
theorem fplb_iff_bot : Line.FPLB C ↔ Kfor C = ⊥ := by
  rw [AnalyticPicard.fplb_iff,injective_iff_map_eq_one]
  constructor
  · intro h
    apply bot_unique
    intro x hx
    have he := (exp_formal hc hf (Exp hc (Multiplicative.ofAdd x))).mpr ⟨x,hx,rfl⟩
    exact exp_injective_formal hc (rigid_of_finite (hf 0)) x hx (h _ he)
  intro h L hL
  obtain ⟨x,hx,rfl⟩ := (exp_formal hc hf L).mp hL
  rw [h] at hx
  have ex : x = 0 := hx
  rw [ex]
  exact map_one (Exp hc)

end Logarithmic

end
end ANNS.ChapterIV.SmoothCurve
