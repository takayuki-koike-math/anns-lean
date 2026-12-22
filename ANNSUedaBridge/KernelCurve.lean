module

public import ANNSUedaBridge.KernelPrinciple

/-! # ANNS IV.6.12. Comparison and the formal principle for reduced curves. -/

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

variable (hr : ReducedAnalyticCurve C) {J : Type} {Ω : Set X}
    {A : System C J Ω} (ha : A.Order 1)
include hc hr ha

/-- IV.6.12 for a compact reduced curve with a unitary normal system. -/
def corollary_6_12 : Multiplicative (Kfor C) ≃* (rho C).ker :=
  formula_307 hc (Line.GlobalJet.finite hr hc ha)

theorem corollary_6_12_apply (x : Multiplicative (Kfor C)) :
    (corollary_6_12 hc hr ha x).val = Exp hc (Multiplicative.ofAdd x.toAdd.val) :=
  formula_307_apply hc (Line.GlobalJet.finite hr hc ha) x

theorem corollary_6_12_fplb : Line.FPLB C ↔ Kfor C = ⊥ :=
  fplb_iff_bot hc (Line.GlobalJet.finite hr hc ha)

theorem fplb_iff_separates :
    Line.FPLB C ↔ ∀ x : (convergent C).HOne,(∀ n,restriction C n x = 0) → x = 0 := by
  rw [corollary_6_12_fplb hc hr ha]
  constructor
  · intro h x hx
    have hm := (mem_Kfor x).mpr hx
    rw [h] at hm
    exact hm
  exact fun h => bot_unique fun x hx => h x ((mem_Kfor _).mp hx)

end Logarithmic

end
end ANNS.ChapterIV.SmoothCurve
