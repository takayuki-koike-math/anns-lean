module

public import ANNS.ChapterIII.HodgeStokes

/-! # ANNS III.2.121. Integration of compactly supported top components is independent of the metric -/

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

theorem sum_density {ι : Type} [Fintype ι] (α : P.BaseForm ⊤) (ha : Carried α K)
    {f : ι → X → ℂ} (hf : ∀ i, P.SmoothOn ⊤ (f i)) (he : ∀ y ∈ K, ∑ i, f i y = 1)
    (y : X) :
    value g α y = ∑ i, value g (scale α (hf i)) y := by
  obtain ⟨a,h⟩ := inside P (U := ⊤) (show y ∈ (⊤ : Opens X) from trivial)
  have hv : α.val a = ∑ i, (scale α (hf i)).val a := by
    apply Bidegree.evaluate_ext
    intro z hz
    rw [map_sum]
    simp_rw [scale_apply α _ _ hz]
    rw [← Finset.sum_smul]
    by_cases ht : a.val.e.symm z ∈ K
    · rw [he _ ht,one_smul]
    · rw [ha a z hz ht,smul_zero]
  simp only [value_eq g _ a h,localDensity,quotient,hv,map_sum,
    Finset.sum_div]

variable [MeasurableSpace X] [BorelSpace X] [SigmaCompactSpace X] [T2Space X]

theorem integral_independent (G : Fundamental.Metric b) (α : P.BaseForm ⊤)
    (ha : Carried α K) (hk : IsCompact K) : integral g α = integral G α := by
  let := b.charted
  let := b.real ∞
  let W (a : P.Inside ⊤) := (a.val.base : Set X)
  obtain ⟨Q⟩ := CompactSmoothPartition.exists_of_isCompact (E := H n) hk (U := W)
    (fun a ↦ a.val.base.isOpen) (fun y _ ↦ mem_iUnion.mpr (inside P (U := ⊤)
      (show y ∈ (⊤ : Opens X) from trivial)))
  let f : Q.Index → X → ℂ := fun i y ↦ Q.weight i y
  have hf (i) : P.SmoothOn ⊤ (f i) := smooth_weight P b (Q.weight i).contMDiff
  have he (y) (hy : y ∈ K) : ∑ i, f i y = 1 := by
    simp only [f,← Complex.ofReal_sum,Q.sum_eq_one y hy,Complex.ofReal_one]
  have hs (i) : Carried (scale α (hf i)) (tsupport (Q.weight i)) :=
    scale_carried _ _ (fun y hy ↦ by simp [f,image_eq_zero_of_notMem_tsupport hy])
  have hsupp (F : Fundamental.Metric b) (i) (y) (hy : y ∉ (Q.chart i).val.base) :
      value F (scale α (hf i)) y = 0 :=
    Carried.value_zero F (hs i) y fun ht ↦ hy (Q.subordinate i ht)
  have decomp (F : Fundamental.Metric b) :
      integral F α = ∑ i, integral F (scale α (hf i)) := by
    unfold integral
    simp_rw [sum_density F α ha hf he]
    exact integral_finsetSum _ fun i _ ↦ Carried.integrable F (hs i) (Q.compact i)
  rw [decomp g,decomp G]
  exact Finset.sum_congr rfl fun i _ ↦
    (integral_chart g _ (Q.chart i) (hsupp g i)).trans
      (integral_chart G _ (Q.chart i) (hsupp G i)).symm

end Hodge

end Presentation

end HolBundle

end ANNS.ChapterIII.ComplexGeometry
