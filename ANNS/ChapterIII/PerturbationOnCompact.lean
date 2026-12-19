module

public import ANNS.ChapterIII.PerturbedHermitianMetric

/-! # ANNS III.2.111. Controlling the determinant ratio uniformly on an arbitrary compact set -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2000000
set_option synthInstance.maxSize 65536
set_option backward.defeqAttrib.useBackward true
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
namespace ANNS.ChapterIII.ComplexGeometry

open AlgebraicGeometry ANNS.ChapterII ANNS.ChapterII.Ringed ComplexTangent Filter Set
open scoped Topology Manifold ContDiff Classical

variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    {n m k : ℕ}

open OneOne Bidegree NormalCoordinates Complex
open scoped Matrix ComplexOrder ComplexConjugate

namespace Fundamental

open Atlas Atlas.Pure
variable {A : Atlas X} (h : A.Pure n) {c d : OpenPartialHomeomorph X (H n)} {z : H n} {x : X}

variable {h}

open Manifold Bundle Bornology
open scoped Bundle InnerProductSpace

namespace Metric

variable (a : Metric h)
local notation "T" => 𝓘(ℝ,H n)

variable (b : Metric h)
open HodgeVolume Bidegree.FiberHodge
set_option backward.defeqAttrib.useBackward true

theorem ratio_mono {v w : Metric h} (hv : Dominates w v) (x : X) :
    ratio a v x ≤ ratio a w x := by
  apply div_le_div_of_nonneg_right _ (det_pos a x).le
  let D := increasingFrame (v.property.1 x) (w.property.1 x).isHermitian
  have h1 : 1 ≤ ∏ i,D.γ i := Finset.one_le_prod₀ (fun i _ ↦ D.ge_one (hv x) i)
  have he := D.ratio
  rw [Bidegree.FiberHodge.diag,Matrix.det_diagonal,← Complex.ofReal_prod] at he
  rw [← he,Complex.re_ofReal_mul]
  exact le_mul_of_one_le_left (det_pos v x).le h1

theorem perturb_ratio (x : X) : Continuous (fun t : ℝ ↦ ratio a (a.perturb b t) x) := by
  have hc : Continuous (fun t : ℝ ↦ (a.perturb b t).val x) := by
    simp only [perturb_apply]
    exact continuous_const.add ((continuous_id.pow 2).smul continuous_const)
  exact (Complex.continuous_re.comp hc.matrix_det).div_const _

theorem perturb_zero (x : X) : ratio a (a.perturb b 0) x = 1 := by
  simp [ratio,perturb_apply,(det_pos a x).ne']

theorem perturb_compact {K : Set X} (hk : IsCompact K) {C : ℝ} (hc : 1 < C) :
    ∃ t : ℝ, 0 < t ∧ ∀ x ∈ K,ratio a (a.perturb b t) x ≤ C := by
  let : Nonempty (Ioi (0 : ℝ)) := ⟨⟨1,one_pos⟩⟩
  let U := fun t : Ioi (0 : ℝ) ↦ {x | ratio a (a.perturb b t) x < C}
  have hU (t : Ioi (0 : ℝ)) : IsOpen (U t) :=
    isOpen_lt (ratio_continuous _ _) continuous_const
  have hK : K ⊆ ⋃ t,U t := by
    intro x _
    have he : ∀ᶠ t in 𝓝[>] (0:ℝ), ratio a (a.perturb b t) x < C :=
      ((a.perturb_ratio b x).continuousAt.continuousWithinAt).eventually
        (gt_mem_nhds ((a.perturb_zero b x).trans_lt hc))
    obtain ⟨t,ht,hx⟩ := (eventually_mem_nhdsWithin.and he).exists
    exact mem_iUnion.mpr ⟨⟨t,ht⟩,hx⟩
  have hm (s t : Ioi (0 : ℝ)) (hle : s ≤ t) : U t ⊆ U s :=
    fun x hx ↦ (a.ratio_mono (a.perturb_mono b (le_of_lt s.property) hle) x).trans_lt hx
  obtain ⟨t,ht⟩ := hk.elim_directed_cover U hU hK
    (fun s t ↦ ⟨min s t,hm _ _ (min_le_left _ _),hm _ _ (min_le_right _ _)⟩)
  exact ⟨t,t.property,fun x hx ↦ le_of_lt (ht hx)⟩

end Metric

end Fundamental

end ANNS.ChapterIII.ComplexGeometry
