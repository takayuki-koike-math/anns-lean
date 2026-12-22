module

public import ANNS.ChapterIII.CupChartMeasure

/-! # ANNS III.2, (202)–(203). Images of the boundary of a smooth full-dimensional simplex are null -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1700000
set_option synthInstance.maxHeartbeats 250000
set_option maxRecDepth 5800
set_option backward.defeqAttrib.useBackward true

open CategoryTheory Set Function Filter MeasureTheory TopologicalSpace
open scoped ContDiff Classical Topology Simplicial TensorProduct
open ANNS ANNS.SimplexCurrents ANNS.SimplexFormStokes
open ANNS.ChapterIII.ComplexTangent
open ANNS.ChapterIII.Bidegree ANNS.ChapterIII.Bidegree.WithFrame
namespace ANNS.ChapterIII.IntersectionCup

variable {n m p q r : ℕ} {Ω : Opens (H n)}

open ComplexGeometry ComplexGeometry.HolBundle ComplexGeometry.HolBundle.Presentation
open Bidegree.WithFrame.Connection Bundle
open ComplexGeometry.ChernProduct
open Dolbeault.ScalarForms Dolbeault.ScalarForms.Smooth.Flatness
open CurrentDR CurrentDR.Pairing
open ANNS.Integral.SimplicialCochains
open scoped Bundle Manifold
variable {M : TopCat.{0}} {A : Atlas M}
    {V : M → Type} [∀ x, AddCommGroup (V x)] [∀ x, Module ℂ (V x)]
    [TopologicalSpace (TotalSpace (H 1) V)] {P : Presentation A V 1}
    {U W : Opens M} {s : ModelSpace p → M}

open ComplexGeometry.Atlas.Paired
open ComplexGeometry.AnalyticGeometry.Integration.Restriction
open ComplexGeometry.HodgeVolume
open Bidegree.FiberHodge

variable [MeasurableSpace M] [BorelSpace M] [CompactSpace M]
    {b : A.Pure n} (g : Fundamental.Metric b)

theorem simplex_margin_null (p : ℕ) :
    MeasureTheory.volume (simplex p \ interior (simplex p)) = 0 := by
  have he := (ae_restrict_iff' (simplex_isCompact p).measurableSet).mp
    (simplex_ae_mem_interior p)
  refine measure_mono_null ?_ (ae_iff.mp he)
  exact fun _ hx h => hx.2 (h hx.1)

theorem local_margin_null {σ : ModelSpace p → H m} {U : Opens (H m)}
    (h : Near σ U) {o : ℤ} (ho : Oriented σ o) :
    MeasureTheory.volume (σ '' (simplex p \ interior (simplex p))) = 0 := by
  obtain ⟨rfl,_⟩ := ho
  have hd : DifferentiableOn ℝ (coordinateMap σ) (simplex (m*2) \ interior (simplex (m*2))) :=
    fun _ hx => (coord_hasDeriv h hx.1).differentiableAt.differentiableWithinAt
  calc
    _ = MeasureTheory.volume (join m ⁻¹' (σ '' (simplex (m*2) \ interior (simplex (m*2))))) := by
      exact (congrArg (fun μ : Measure (H m) =>
        μ (σ '' (simplex (m*2) \ interior (simplex (m*2))))) (paired_lebesgue m).map_eq.symm).trans
          ((join m).toHomeomorph.measurableEmbedding.map_apply MeasureTheory.volume _)
    _ = 0 := by
      rw [coord_image]
      exact addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero MeasureTheory.volume
        hd (simplex_margin_null _)

theorem chart_null (a : P.Display) (S : Set M) (hs : S ⊆ a.base)
    (h : MeasureTheory.volume (a.e '' S) = 0) : dV g S = 0 := by
  have hz : ∀ᵐ z ∂MeasureTheory.volume,z ∉ a.e '' S := by
    rw [ae_iff]
    simpa only [not_not,ofPred_mem_eq] using h
  have hb : ∀ᵐ x ∂(dV g).restrict (a.base : Set M),x ∉ S := by
    apply Hodge.display_ae g a
    filter_upwards [ae_restrict_of_ae hz,ae_restrict_mem a.domain.isOpen.measurableSet]
      with z he hd
    exact fun hz => he ⟨_,hz,a.e.right_inv hd.1⟩
  have hu := (ae_restrict_iff' a.base.isOpen.measurableSet).mp hb
  refine measure_mono_null ?_ (ae_iff.mp hu)
  exact fun _ hx h => h (hs hx) hx

theorem cell_ae (h : InCharts A s) (a : P.Display) (ha : Fits s a.base)
    {o : ℤ} (ho : Oriented (a.e ∘ s) o) :
    s '' simplex p =ᵐ[dV g] s '' interior (simplex p) := by
  have hz : dV g (s '' (simplex p \ interior (simplex p))) = 0 := by
    apply chart_null g a
    · rintro _ ⟨y,hy,rfl⟩
      exact ha hy.1
    rw [← image_comp]
    exact local_margin_null (h.display _ ha) ho
  have e : ∀ᵐ x ∂dV g,x ∉ s '' (simplex p \ interior (simplex p)) := by
    rw [ae_iff]
    simpa only [not_not,ofPred_mem_eq] using hz
  filter_upwards [e] with x hx
  constructor
  · rintro ⟨y,hy,rfl⟩
    exact ⟨y,Classical.byContradiction fun k => hx ⟨y,⟨hy,k⟩,rfl⟩,rfl⟩
  exact fun h => image_mono interior_subset h

end ANNS.ChapterIII.IntersectionCup
