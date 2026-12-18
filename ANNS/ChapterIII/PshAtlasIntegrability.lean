module

public import ANNS.ChapterIII.PshAtlasDensity

/-! # ANNS III.2.83. Chartwise local integrability for nontrivial components, with arbitrary Haar normalizations. -/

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

theorem PshOn.integrable_coords (h : A.PshOn u U) (ho : IsOpen U)
    (hn : NontrivialComponents U u) (ha : A.Admits a)
    (μ : Measure (H a.dim)) [μ.IsAddHaarMeasure] :
    LocallyIntegrableOn (realValue u ∘ a.e.symm) (coordsOn a U) μ ∧
      ∀ᵐ z ∂μ.restrict (coordsOn a U),u (a.e.symm z) ≠ ⊥ := by
  have hd (z) (hz : z ∈ coordsOn a U) : z ∈ closure {y | u (a.e.symm y) ≠ ⊥} := by
    have he := (closure_coords (a.e.map_target hz.1)).mpr (h.dense ho hn hz.2)
    rwa [a.e.right_inv hz.1] at he
  have he (z) (hz : z ∈ coordsOn a U) :=
    (psh_coords ha h).local_ball μ (open_coords a ho) hz (hd z hz)
  constructor
  · intro z hz
    obtain ⟨W,hw,_,_,hi⟩ := he z hz
    exact ⟨W,mem_nhdsWithin_of_mem_nhds hw,hi⟩
  apply ae_from_local
  intro z hz
  obtain ⟨W,hw,_,ha,_⟩ := he z hz
  exact ⟨W,hw,ha⟩

theorem PshOn.unique_coords (hu : A.PshOn u U) (hw : A.PshOn w U) (ho : IsOpen U)
    (he : ∀ x ∈ U,∃ a : Chart X,A.Admits a ∧ x ∈ a.e.source ∧
      u ∘ a.e.symm =ᵐ[volume.restrict (coordsOn a U)] w ∘ a.e.symm) : EqOn u w U := by
  intro x hx
  obtain ⟨a,ha,hs,h⟩ := he x hx
  have he' := unique_ae (open_coords a ho) (psh_coords ha hu) (psh_coords ha hw) h
    (mem_coords hs hx)
  simpa only [Function.comp_apply,a.e.left_inv hs] using he'

end Atlas

end ANNS.ChapterIII.ComplexGeometry
