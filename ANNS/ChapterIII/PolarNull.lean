module

public import ANNS.ChapterIII.PolarDensity

/-! # ANNS III.2.93. Arbitrary pluripolar sets are null for every chart and every Haar normalization. -/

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
namespace Atlas

open ANNS.ChapterIII.Pluriharmonic
open scoped ComplexConjugate

variable {A : Atlas X} {B : Atlas Y} {F : X → Y} {a : Chart X} {b : Chart Y}
  {x : X} {f g : X → ℂ} {h : Y → ℂ} {U V : Set X}

open Plurisubharmonic Metric

variable {u w : X → WithBot ℝ} {v : Y → WithBot ℝ} {d : Chart X} {r : X → ℝ}

open MeasureTheory

variable {E L T : Set X} {φ ψ : X → WithBot ℝ}

theorem Pluripolar.ae_outside (he : A.Pluripolar E) (ha : A.Admits a)
    (μ : Measure (H a.dim)) [μ.IsAddHaarMeasure] (U : Set X) :
    ∀ᵐ z ∂μ.restrict (coordsOn a U), a.e.symm z ∉ E := by
  apply ae_from_local
  intro z hz
  obtain ⟨W,p,ho,hc,hx,hp,hn,ht⟩ := he (a.e.symm z)
  have hh : z ∈ coordsOn a W := ⟨hz.1,hx⟩
  have hq := (hp.integrable_coords ho (nontrivial_of_connected hc.isPreconnected hn) ha μ).2
  refine ⟨_,(open_coords a ho).mem_nhds hh,?_⟩
  filter_upwards [hq,ae_restrict_mem (open_coords a ho).measurableSet] with y hy hy'
  exact fun h ↦ hy (ht _ hy'.2 h)

theorem Pluripolar.null (he : A.Pluripolar E) (ha : A.Admits a)
    (μ : Measure (H a.dim)) [μ.IsAddHaarMeasure] : μ (coordsOn a E) = 0 := by
  have hs := (ae_restrict_iff' (open_coords a isOpen_univ).measurableSet).mp
    (he.ae_outside ha μ univ)
  have ht : ∀ᵐ z ∂μ,z ∉ coordsOn a E := hs.mono fun _ h hz ↦ h ⟨hz.1,trivial⟩ hz.2
  simpa only [ae_iff,not_not,Set.ofPred_mem_eq] using ht

theorem Pluripolar.determines (he : A.Pluripolar E) (ho : IsOpen U)
    (hu : A.PshOn u U) (hw : A.PshOn w U) (h : EqOn u w (U \ E)) : EqOn u w U := by
  refine hu.unique_coords hw ho fun x _ ↦ ⟨_,A.admits_chart x,A.mem x,?_⟩
  filter_upwards [he.ae_outside (A.admits_chart x) volume U,
    ae_restrict_mem (open_coords (A.chart x) ho).measurableSet] with y hy hy'
  exact h ⟨hy'.2,hy⟩

end Atlas

end ANNS.ChapterIII.ComplexGeometry
