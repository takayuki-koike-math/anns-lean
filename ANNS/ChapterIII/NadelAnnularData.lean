module

public import ANNS.ChapterIII.NadelDerivativeBound

/-! # ANNS III.2.134. Constructing the right hand side supported off the center -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory TopologicalSpace Opposite
namespace ANNS.ChapterIII.ComplexGeometry
open AlgebraicGeometry ANNS.ChapterII ANNS.ChapterII.Ringed Filter Set MeasureTheory
open WeightedIntegral
open scoped Topology Classical ENNReal

namespace Multiplier

open PointBlowup Hardy ComplexTangent HodgeVolume
open scoped ContDiff NNReal
variable {X : Type} [TopologicalSpace X] {A : Atlas X} {x : X} {n k : ℕ}
    (c : Center A x n)

open HolBundle HolBundle.Presentation HolBundle.Presentation.Hodge CauchyRiemann
open Bundle
variable {V : X → Type} [∀ y,AddCommGroup (V y)] [∀ y,Module ℂ (V y)]
    [TopologicalSpace (TotalSpace (H 1) V)] {P : Presentation A V 1}
open Bidegree Bidegree.WithFrame DisplayProbe
open scoped TensorProduct
variable {U : Opens X} {χ : X → ℝ} {a : P.Inside ⊤}
variable {b : A.Pure k} (g : Fundamental.Metric b) (h : P.Metric)

variable [T2Space X]

theorem annular_data (ha : ∀ y,y ∈ a.val.base)
    (s : A.Ring U) (hχ : A.RealCOn ∞ χ univ) (hk : HasCompactSupport χ)
    (ht : tsupport χ ⊆ U) (he : ∀ᶠ y in 𝓝 x,χ y = 1) :
    ∃ (K : Set X) (u v : Tests P a.val.dim 0),
      IsCompact K ∧ K ⊆ tsupport χ ∧ x ∉ K ∧
      readCanonical g h a (testField g h v) = cut χ (Atlas.extend s) ∧
      (∀ y ∉ K, testField g h (testD P a.val.dim 0 v) y = 0) ∧
      ∀ y, testField g h (testD P a.val.dim 0 v) y =
        Atlas.extend s y • testField g h (testD P a.val.dim 0 u) y := by
  obtain ⟨N,hN,ho,hx⟩ := mem_nhds_iff.mp he
  have has : tsupport χ ⊆ a.val.base := fun y _ ↦ ha y
  obtain ⟨u,_,hu⟩ := exists_slot_test (of_cutoff P hχ) a hk (isClosed_tsupport χ)
    has (fun _ hy ↦ by simp [image_eq_zero_of_notMem_tsupport hy])
  obtain ⟨v,hv',hv⟩ := exists_slot_test (cut_smooth P hχ ht s) a hk (isClosed_tsupport χ)
    has (fun _ hy ↦ by simp [cut,image_eq_zero_of_notMem_tsupport hy])
  have hd := Reads.diff_field g h (a := a) (s := s) (ht := ht) (hχ := hχ)
    (v := v) (u := u) hv hu ha
  refine ⟨tsupport χ \ N,u,v,IsCompact.diff hk ho,sdiff_subset,fun h ↦ h.2 hx,
    Reads.coefficient g h (a := a) (hw := cut_smooth P hχ ht s) (v := v) hv ha,?_,hd⟩
  intro y hy
  by_cases h1 : y ∈ N
  · rw [hd,Reads.diff_zero g h (a := a) (hχ := hχ) (u := u) hu ha (mem_of_superset (ho.mem_nhds h1) hN),smul_zero]
  have h2 : y ∉ tsupport χ := fun h ↦ hy ⟨h,h1⟩
  have h3 : Supported (testD P a.val.dim 0 v).val (tsupport χ) :=
    hv'.anti (isClosed_tsupport χ)
  have h4 := fieldMass_test_off g h (SingularMetric.ofSmooth h) _ h3 h2
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp
    ((mul_eq_zero.mp h4).resolve_left (bundleWeight_pos _ _ _).ne'))

end Multiplier

end ANNS.ChapterIII.ComplexGeometry
