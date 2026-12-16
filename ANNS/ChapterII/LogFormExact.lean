module

public import ANNS.ChapterII.LogFormPeriods

/-! # ANNS II.3.84 and Exercise II.2, Appendix p.885. Vanishing, smooth logarithms and the integral obstruction on every loop. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite

namespace ANNS.ChapterII.Primitive.LogForm

open OrderedCech.TopologicalComparison OrderedCech.Comparison
open NativeCechForms NativeCechFlat NativeIdentityCanonical NativeIdentityFlat
open BundleConnection.Primal
open scoped ContDiff Manifold Topology
attribute [local instance] OrderedCech.has_ext
variable (E : Type) {M : TopCat.{0}} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [ChartedSpace E M] [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ,E) ∞ M]
    [T2Space M] [SigmaCompactSpace M] {κ : Type} (U : κ → Opens M)
local notation "c₀" => cocycle M 1
local notation "hc₀" => flat M 1
local notation "A₀" => NativeIdentityCanonical.atlas M 1 E
local notation "ht₀" => transitions M 1

open SmoothExponentialSequence ANNS.AlgebraicTopology Bundle
variable (g : C(M,ℂˣ)) (hg : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,ℂ) ∞ (fun x ↦ (g x).val))
    (D : SmoothBundle.AdaptedCenters (E := E) (Fin 1 → ℂ) (Trivial M (Fin 1 → ℂ)))

open ManifoldSimplexCurrents CechPeriod SmoothSingular LocalDeRham
open Integral.SimplicialCochains OrderedCech.TopologicalComparison.DegreeOne

theorem exact_iff_boundary :
    dlogClass E g hg D = 0 ↔ UnitBoundary.δ g = 0 := by
  constructor
  · intro h
    let := ChartedSpace.locallyPathConnectedSpace E M
    rw [UnitBoundary.zero_iff,UnitBoundary.logarithm_iff]
    intro x p
    have e := exercise_II_2_loop E g hg D p
    rw [h,map_zero,map_zero,eq_neg_iff_add_eq_zero,zero_add] at e
    exact Int.cast_eq_zero.mp e
  · intro h
    apply (formsToExt E D 1).injective
    rw [exercise_II_2_deRham,h,map_zero,map_zero]

theorem exact_iff_periods :
    dlogClass E g hg D = 0 ↔
      ∀ (x : M) (p : Path x x), winding (loopClass (UnitBoundary.normalizedLoop g p)) = 0 := by
  let := ChartedSpace.locallyPathConnectedSpace E M
  rw [exact_iff_boundary,UnitBoundary.zero_iff,UnitBoundary.logarithm_iff]

open ANNS.LineClass in
theorem exact_iff_logarithm :
    dlogClass E g hg D = 0 ↔
      ∃ F : M → ℂ, ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,ℂ) ∞ F ∧ ∀ x, Complex.exp (F x) = (g x).val := by
  rw [exact_iff_boundary]
  constructor
  · intro h
    rw [← boundary_exp E g hg] at h
    obtain ⟨b,hb⟩ := Sheaf.H.longSequence_equiv₀_exact₃ (sequence_exact E M)
      (isTerminalTop (α := Opens M)) (smoothSection E g hg) h
    let l : M → ℂ := fun x ↦ b.val ⟨x,trivial⟩
    have hl : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,ℂ) ∞ l := by
      intro x
      apply (contMDiffAt_subtype_iff (x := (⟨x,trivial⟩ : (⊤ : Opens M)))).mp
      exact (show ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,ℂ) ∞ b.val from b.property) _
    refine ⟨fun x ↦ l x * LineClass.period,(contMDiff_iff_contDiff.mpr
      (show ContDiff ℝ ∞ (fun z : ℂ ↦ z * LineClass.period) from
        contDiff_id.mul contDiff_const)).comp hl,fun x ↦ ?_⟩
    exact congrArg (fun s : OrderedCech.S (units E M).obj ⊤ ↦
      (s.val ⟨x,trivial⟩).toMul.val) hb
  · rintro ⟨F,hF,he⟩
    refine (UnitBoundary.zero_iff _).mpr
      ⟨⟨fun x ↦ F x / LineClass.period,hF.continuous.div_const _⟩,fun x ↦ ?_⟩
    apply Units.ext
    change Complex.exp (F x / LineClass.period * LineClass.period) = (g x).val
    rw [div_mul_cancel₀ _ period_ne,he]

end ANNS.ChapterII.Primitive.LogForm
