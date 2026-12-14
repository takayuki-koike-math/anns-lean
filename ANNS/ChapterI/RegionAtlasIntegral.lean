module

public import ANNS.ChapterI.AtlasExteriorIntegral
public import ANNS.ChapterI.OrientedAtlasChanges

/-! # Restricting oriented atlas integrals to a geometric region

The coordinate regions are measurable sets representing one actual subset of
the manifold. Restriction is multiplication by their indicators. Local
integrability, determinant compatibility, and independence of compact support
and partitions follow from the existing atlas integral.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set Function Filter Topology MeasureTheory TopologicalSpace
open scoped ContDiff Manifold

namespace ANNS.OrientedAtlasIntegral

variable {E M A : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace M] [MeasurableSpace E]
    (c : A → OpenPartialHomeomorph M E) (Ω : Set M)

/-- Only coordinate sets and their equality with the actual region are data. -/
structure RegionCharts where
  region : A → Set E
  measurable : ∀ i,MeasurableSet (region i)
  mem_iff : ∀ i y,y ∈ (c i).target → (y ∈ region i ↔ (c i).symm y ∈ Ω)

namespace RegionCharts
variable {c Ω} (R : RegionCharts c Ω)

def restrictCoefficients (f : A → E → ℂ) : A → E → ℂ :=
  fun i ↦ (R.region i).indicator (f i)

omit [NormedSpace ℝ E] in
theorem restrictCoefficients_supported {K : Set M} {f : A → E → ℂ}
    (hf : Supported c K f) : Supported c K (R.restrictCoefficients f) := by
  intro i y hy hx
  classical
  by_cases hr : y ∈ R.region i
  · rw [restrictCoefficients,indicator_of_mem hr,hf i y hy hx]
  · exact indicator_of_notMem hr _

omit [NormedSpace ℝ E] in
theorem restrictCoefficients_locallyIntegrable (μ : Measure E) {f : A → E → ℂ}
    (hf : ∀ i,LocallyIntegrableOn (f i) (c i).target μ) :
    ∀ i,LocallyIntegrableOn (R.restrictCoefficients f i) (c i).target μ := by
  intro i x hx
  obtain ⟨s,hs,hi⟩ := hf i x hx
  exact ⟨s,hs,hi.indicator (R.measurable i)⟩

omit [NormedSpace ℝ E] in
theorem mem_change {B : Type*} (d : B → OpenPartialHomeomorph M E)
    (S : RegionCharts d Ω) (i : A) (j : B) {y : E}
    (hy : y ∈ ((c i).symm.trans (d j)).source) :
    y ∈ R.region i ↔ ((c i).symm.trans (d j) y) ∈ S.region j := by
  change y ∈ R.region i ↔ (d j) ((c i).symm y) ∈ S.region j
  have hs : (c i).symm y ∈ (d j).source := hy.2
  rw [R.mem_iff i y hy.1,S.mem_iff j _ ((d j).map_source hs)]
  rw [(d j).left_inv hs]

theorem restrictCoefficients_mixed {B : Type*} (d : B → OpenPartialHomeomorph M E)
    (S : RegionCharts d Ω) {f : A → E → ℂ} {g : B → E → ℂ}
    (hf : ∀ i j y,y ∈ ((c i).symm.trans (d j)).source →
      f i y=(fderiv ℝ ((c i).symm.trans (d j)) y).det • g j ((c i).symm.trans (d j) y)) :
    ∀ i j y,y ∈ ((c i).symm.trans (d j)).source →
      R.restrictCoefficients f i y=(fderiv ℝ ((c i).symm.trans (d j)) y).det •
        S.restrictCoefficients g j ((c i).symm.trans (d j) y) := by
  intro i j y hy
  classical
  by_cases hr : y ∈ R.region i
  · rw [restrictCoefficients,restrictCoefficients,indicator_of_mem hr,
      indicator_of_mem ((R.mem_change d S i j hy).mp hr),hf i j y hy]
  · rw [restrictCoefficients,restrictCoefficients,indicator_of_notMem hr,
      indicator_of_notMem (mt (R.mem_change d S i j hy).mpr hr),smul_zero]

theorem restrictCoefficients_compatible {f : A → E → ℂ} (hf : Compatible c f) :
    Compatible c (R.restrictCoefficients f) := R.restrictCoefficients_mixed c R hf

omit [NormedSpace ℝ E] in
theorem restrictCoefficients_sum {J : Type*} (s : Finset J) (f : J → A → E → ℂ) :
    R.restrictCoefficients (∑ j ∈ s,f j)=∑ j ∈ s,R.restrictCoefficients (f j) := by
  classical
  funext i y
  by_cases hy : y ∈ R.region i <;> simp [restrictCoefficients,hy]

variable [ChartedSpace E M] [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ,E) ∞ M]
    [T2Space M] [SigmaCompactSpace M] [BorelSpace E]
    (μ : Measure E) [Measure.IsAddHaarMeasure μ] (C : OrientedCover c)

def integral (K : Compacts M) (f : A → E → ℂ) : ℂ :=
  OrientedAtlasIntegral.integral c μ C K (R.restrictCoefficients f)

theorem integral_support_independent (K L : Compacts M) (f : A → E → ℂ)
    (hf : ∀ i,LocallyIntegrableOn (f i) (c i).target μ)
    (hK : Supported c K f) (hL : Supported c L f) (hfc : Compatible c f) :
    R.integral μ C K f=R.integral μ C L f :=
  OrientedAtlasIntegral.integral_support_independent c μ C K L _
    (R.restrictCoefficients_locallyIntegrable μ hf) (R.restrictCoefficients_supported hK)
    (R.restrictCoefficients_supported hL) (R.restrictCoefficients_compatible hfc)

theorem integral_eq_chart (K : Compacts M) (f : A → E → ℂ)
    (hf : ∀ i,LocallyIntegrableOn (f i) (c i).target μ)
    (hK : Supported c K f) (hfc : Compatible c f) (j : A) (hKj : (K : Set M) ⊆ (c j).source) :
    R.integral μ C K f=∫ y in (c j).target ∩ R.region j,f j y ∂μ := by
  rw [integral,OrientedAtlasIntegral.integral_eq_chart c μ C K _
    (R.restrictCoefficients_locallyIntegrable μ hf) (R.restrictCoefficients_supported hK)
    (R.restrictCoefficients_compatible hfc) j hKj]
  rw [restrictCoefficients,integral_indicator (R.measurable j),
    Measure.restrict_restrict (R.measurable j),inter_comm]

omit [Measure.IsAddHaarMeasure μ] in
theorem integral_sum {J : Type*} (s : Finset J) (K : Compacts M) (f : J → A → E → ℂ)
    (hf : ∀ j ∈ s,∀ i,LocallyIntegrableOn (f j i) (c i).target μ) :
    R.integral μ C K (∑ j ∈ s,f j)=∑ j ∈ s,R.integral μ C K (f j) := by
  unfold integral
  rw [restrictCoefficients_sum]
  exact OrientedAtlasIntegral.integral_sum c μ C s K _
    (fun j hj ↦ R.restrictCoefficients_locallyIntegrable μ (hf j hj))

omit [Measure.IsAddHaarMeasure μ] in
theorem integral_congr (K : Compacts M) (f g : A → E → ℂ)
    (hfg : ∀ i y,y ∈ (c i).target → f i y=g i y) :
    R.integral μ C K f=R.integral μ C K g := by
  apply OrientedAtlasIntegral.integral_congr_ae
  intro i
  filter_upwards [ae_restrict_mem (c i).open_target.measurableSet] with y hy
  classical
  by_cases hr : y ∈ R.region i <;> simp [restrictCoefficients,hr,hfg i y hy]

theorem integral_change_cover {B : Type*} (d : B → OpenPartialHomeomorph M E)
    (S : RegionCharts d Ω) (D : OrientedCover d) (K : Compacts M)
    (f : A → E → ℂ) (g : B → E → ℂ)
    (hf : ∀ i,LocallyIntegrableOn (f i) (c i).target μ)
    (hg : ∀ j,LocallyIntegrableOn (g j) (d j).target μ)
    (hK : Supported c K f) (hL : Supported d K g)
    (hpos : ∀ i j y,y ∈ ((c i).symm.trans (d j)).source →
      0 < (fderiv ℝ ((c i).symm.trans (d j)) y).det)
    (hfg : ∀ i j y,y ∈ ((c i).symm.trans (d j)).source →
      f i y=(fderiv ℝ ((c i).symm.trans (d j)) y).det • g j ((c i).symm.trans (d j) y)) :
    R.integral μ C K f=S.integral μ D K g :=
  OrientedAtlasIntegral.integral_change_cover μ c d C D K _ _
    (R.restrictCoefficients_locallyIntegrable μ hf) (S.restrictCoefficients_locallyIntegrable μ hg)
    (R.restrictCoefficients_supported hK) (S.restrictCoefficients_supported hL) hpos
    (R.restrictCoefficients_mixed d S hfg)

end RegionCharts
end ANNS.OrientedAtlasIntegral
