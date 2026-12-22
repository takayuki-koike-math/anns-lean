module

public import ANNS.ChapterIII.ScalarProbe

/-! # ANNS III.2.107. Uniform comparison on compact sets by normalizing a coefficient array -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
namespace ANNS.ChapterIII.ComplexGeometry

open AlgebraicGeometry ANNS.ChapterII ANNS.ChapterII.Ringed ComplexTangent Filter Set
open scoped Topology Manifold ContDiff Classical

variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    {n m k : ℕ}

namespace HolBundle

open Atlas Function Matrix Bundle GeometricDescent
open scoped CousinData.Vector Bundle

variable {A : Atlas X} {x : X} {r s t : ℕ}

variable {V : X → Type} [∀ x, AddCommGroup (V x)] [∀ x, Module ℂ (V x)]
    [TopologicalSpace (TotalSpace (H r) V)]

namespace Presentation

variable (P : Presentation A V r)

open Bidegree Bidegree.WithFrame
open scoped TensorProduct

variable {U T R : Opens X} {p q : ℕ}

open Bidegree.WithFrame.Connection Bidegree.FiberHodge OneOne
open scoped ComplexOrder ComplexConjugate

variable {P} {b : A.Pure n} (g : Fundamental.Metric b)

namespace Hodge

variable (P) (U : Opens X)

variable {P U}
open MeasureTheory HodgeVolume
variable {K : Set X}

variable (h : P.Metric)

open scoped InnerProductSpace

namespace DisplayProbe

open TensorProduct


open scoped SchwartzMap
open Friedrichs LineDeriv
variable {a : P.Inside ⊤}

theorem compact_metric {Z E : Type} [TopologicalSpace Z] [NormedAddCommGroup E]
    [NormedSpace ℂ E] [FiniteDimensional ℂ E] {T : Set Z} (ht : IsCompact T)
    (G : Z → E → ℝ)
    (hc : ContinuousOn (Function.uncurry G) (T ×ˢ univ))
    (hp : ∀ z ∈ T, ∀ v, v ≠ 0 → 0 < G z v)
    (hm : ∀ z ∈ T, ∀ v (c : ℝ), G z ((c : ℂ) • v) = c ^ 2 * G z v) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z ∈ T, ∀ v, ‖v‖ ^ 2 ≤ C * G z v := by
  let S := Metric.sphere (0 : E) 1
  have ne (w : E) (hw : w ∈ S) : w ≠ 0 := by
    intro h
    simp [S,h] at hw
  have hi : ContinuousOn (fun y : Z × E ↦ (G y.1 y.2)⁻¹) (T ×ˢ S) :=
    (hc.mono (prod_mono Subset.rfl (subset_univ _))).inv₀
      (fun y hy ↦ (hp y.1 hy.1 y.2 (ne y.2 hy.2)).ne')
  obtain ⟨C,hC⟩ := (ht.prod (isCompact_sphere (0 : E) 1)).exists_bound_of_continuousOn hi
  refine ⟨max C 0,le_max_right _ _,fun z hz v ↦ ?_⟩
  by_cases hv : v = 0
  · have he := hm z hz 0 0
    simp only [Complex.ofReal_zero,zero_smul,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,
      zero_pow,zero_mul] at he
    simp [hv,he]
  let w := ((‖v‖⁻¹ : ℝ) : ℂ) • v
  have hn := norm_pos_iff.mpr hv
  have hw : w ∈ S := by
    unfold S w
    rw [Metric.mem_sphere,dist_zero_right,norm_smul,Complex.norm_real,Real.norm_of_nonneg
      (by positivity),inv_mul_cancel₀ hn.ne']
  have hb := hC (z,w) ⟨hz,hw⟩
  have he := (inv_le_iff_one_le_mul₀ (hp z hz w (ne w hw))).mp
    (((Real.le_norm_self _).trans hb).trans (le_max_left C 0))
  unfold w at he
  rw [hm z hz,inv_pow] at he
  field_simp at he
  nlinarith

end DisplayProbe

end Hodge

end Presentation

end HolBundle

end ANNS.ChapterIII.ComplexGeometry
