module

public import ANNS.ChapterIII.ProjectionDensity
public import ANNS.ChapterIII.CurrentCoordinates
public import ANNS.ChapterIII.IntegrationCarrier

/-! # ANNS III.2.142, (198)–(199). The mass assigned to a point by the geometric integral -/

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
open Coherence ANNS.ChapterII.SheafModules

variable {R T : LocRingSpC} {x : R.space} {U V W : Opens R.space} {n m k : ℕ}

namespace AnalyticGeometry

open QuotientCoherence (germAt germAt_res)

variable {A B : Set R.space} {D : Opens (H n)}

open LocalCoordinates

namespace Integration

open Reduction Modification Resolution Dimension LocRingSpC
attribute [local instance] OpenLift.incl_open
open scoped ENat

variable {p q : ℕ} {S : LocRingSpC} {π : T ⟶ R}

namespace Source
open Atlas.Paired MeasureTheory Bundle ManifoldPullback OrientedAtlasIntegral

variable (s : Source R A) (h : IsComplexManifold R) (a : h.chart.atlas.Pure n)
    (b : s.smooth.chart.atlas.Pure p)

open ManifoldSimplexCurrents ManifoldExteriorDerivative

variable (C : Centers h a) (K : CompactExhaustion R.space)

open Slicing Bidegree



local instance : Subsingleton (Model 0) :=
  ⟨fun _ _ => funext fun i => Fin.elim0 i⟩

theorem zero_integral (f : Model 0 → ℂ) :
    (∫ z : Model 0, f z) = f 0 := by
  have hv : (volume : Measure (Model 0)) univ = 1 := by
    change Measure.pi (fun _ : Fin (0*2) => (volume : Measure ℝ)) univ = 1
    rw [Measure.pi_univ]
    simp
  have he : f = fun _ => f 0 := funext fun z => congrArg f (Subsingleton.elim z 0)
  conv_lhs => rw [he]
  rw [integral_const,Measure.real,hv]
  simp

theorem point_density (b₀ : s.smooth.chart.atlas.Pure 0) {q : R.space}
    {L : H n →L[ℂ] H 0} {ψ : H n → ℂ}
    {f : Test h a C K (0*2)} (hf : Horizontal h a C K q L ψ f)
    (hp : ∀ y, s.project y = x) (hx : x ∈ (a.coord q).source)
    (y : s.domain.space) :
    s.density h a b₀ C f.val y 0 = ψ (a.coord q x) := by
  have hz : (0:Model 0) ∈ (coord b₀ y).target := by
    rw [Subsingleton.elim (0:Model 0) (coord b₀ y y)]
    exact (coord b₀ y).map_source (Atlas.Paired.mem b₀ y)
  have ht : (0:Model 0) ∈ s.patch h a b₀ q y := ⟨hz,by rw [hp]; exact hx⟩
  rw [s.horizontal_density h a b₀ C K q L ψ y hf ht,s.projection_det h a b₀ q L y ht]
  have hd (g : Module.End ℂ (H 0)) : LinearMap.det g = 1 := by
    rw [show g = 1 from Subsingleton.elim _ _,map_one]
  rw [hd,Complex.normSq_one,abs_one,one_smul,view,Function.comp_apply,
    Function.comp_apply,hp]

theorem point_integral [Subsingleton s.domain.space] (y : s.domain.space)
    (b₀ : s.smooth.chart.atlas.Pure 0) {q : R.space} {L : H n →L[ℂ] H 0} {ψ : H n → ℂ}
    {f : Test h a C K (0*2)} (hf : Horizontal h a C K q L ψ f)
    (hp : ∀ z, s.project z = x) (hx : x ∈ (a.coord q).source) :
    s.current h a b₀ C K f = ψ (a.coord q x) := by
  let := charted b₀
  obtain ⟨w,_⟩ := s.positive_weights b₀ (s.pulledCarrier h a C K f)
  rw [s.current_sum h a b₀ C K f w]
  trans ∑ i : w.Index,w.weight i y • ψ (a.coord q x)
  · refine Finset.sum_congr rfl fun i _ => ?_
    have ht : (coord b₀ (w.chart i)).target = univ := by
      refine eq_univ_of_forall fun z => ?_
      rw [Subsingleton.elim z (coord b₀ (w.chart i) (w.chart i))]
      exact (coord b₀ (w.chart i)).map_source (Atlas.Paired.mem b₀ _)
    rw [chartIntegral,ht,setIntegral_univ,zero_integral,
      Subsingleton.elim ((coord b₀ (w.chart i)).symm 0) y,
      s.point_density h a C K b₀ hf hp hx]
  by_cases he : ψ (a.coord q x) = 0
  · simp [he]
  have hy : y ∈ s.pulledCarrier h a C K f := by
    change s.project y ∈ carrier h a C K f
    rw [hp]
    exact hf.captures _ hx he
  rw [← Finset.sum_smul,w.sum_eq_one y hy,one_smul]


end Source

end Integration

end AnalyticGeometry

end ANNS.ChapterIII.ComplexGeometry