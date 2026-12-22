module

public import ANNS.ChapterIII.ComplexChartExtension


/-! # ANNS III.2.103, 118. The bidimension of a current expressed on coordinate tests -/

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

namespace Siu

open Integration

open Reduction Modification Resolution Dimension LocRingSpC
attribute [local instance] OpenLift.incl_open
open scoped ENat

variable {p q : ℕ} {S : LocRingSpC} {π : T ⟶ R}

open Source
open scoped ComplexOrder

variable (h : IsComplexManifold R) (a : h.chart.atlas.Pure n)
    (C : Centers h a) (K : CompactExhaustion R.space)

open Weil (Component)
open ManifoldExteriorDerivative Atlas.Potential
open Integration.DivisorCurrent (Family Terms)
open scoped Manifold



namespace Localized
open ChartScalarReconstruction Bundle ManifoldPullback OrientedAtlasIntegral ManifoldSimplexCurrents
open Bidegree.Frame Bidegree.Frame.Localization
open scoped TensorProduct ComplexConjugate
set_option maxRecDepth 4096

variable (b : R.space) {Ω Ω' : Opens (H n)} (i : Ω ≤ Lelong.domain h a b)

open Bidegree (Alg forms ofType word pure_mem back_type)
open ExteriorAlgebra

theorem extend_on (d : ℕ) (η : Tests Ω) {z : H n} (hz : z ∈ (a.coord b).target) :
    chartLM h a C K d b z (extend h a C K b i d η) = realTest d z η :=
  ofTest_on h a C K b i d η hz

theorem extend_off (d : ℕ) (η : Tests Ω) (hx : x ∉ (a.coord b).source) :
    pointLM h a C K d x (extend h a C K b i d η) = 0 :=
  ofTest_off h a C K b i d η hx

theorem wrong_degree {d j k : ℕ} (hne : j+k ≠ d) (φ : Bidegree.Test Ω)
    (r : Fin j → H n) (s : Fin k → H n) :
    extend h a C K b i d (φ ⊗ₜ[ℂ] (word .hol r * word .anti s)) = 0 := by
  apply test_ext h a C K b
  · intro x hx
    rw [extend_off _ _ _ _ _ _ _ _ hx,map_zero]
  intro z hz
  rw [extend_on _ _ _ _ _ _ _ _ hz,map_zero,realTest_tmul,word,word,ιMulti_mul_ιMulti]
  apply ContinuousAlternatingMap.ext
  intro v
  rw [ContinuousAlternatingMap.smul_apply,realize_apply,evaluate_other v _ hne]
  exact mul_zero _

theorem typed {d j k : ℕ} (φ : Bidegree.Test Ω) (r : Fin j → H n) (s : Fin k → H n) :
    HasType h a C j k (extend h a C K b i d (φ ⊗ₜ[ℂ] (word .hol r * word .anti s))).val := by
  intro x
  by_cases hx : x ∈ (a.coord b).source
  · let L := changeAt h a x b
    let v := φ (a.coord b x) • (word .hol r * word .anti s)
    have hv : ofType j k v := by
      unfold ofType v
      rw [TensorProduct.tmul_smul]
      exact Submodule.smul_mem _ _ (pure_mem _ _ _)
    refine ⟨_,back_type (LinearMap.toMatrix' L.toLinearMap) hv,?_⟩
    apply ContinuousAlternatingMap.ext
    intro w
    rw [change_point h a C _ hx]
    exact (DFunLike.congr_fun (extend_on h a C K b i d _
      ((a.coord b).map_source hx)) _).trans (realize_pull L w v)
  exact ⟨0,by simp [ofType],(extend_off h a C K b i d _ hx).trans (map_zero _).symm⟩

/-- The exterior algebra convention for the complex volume differs by 2^n. -/
def read (T₀ : Current h a C K) : Tests Ω →ₗ[ℂ] ℂ :=
  ((2:ℂ)^n)⁻¹ • T₀.toLinearMap.comp (extend h a C K b i ((n-1)*2))

variable {h a C K} {T₀ : Current h a C K}

theorem read_type (ht : Siu.Positive h a C K T₀) :
    Bidimension (n-1) (n-1) (read h a C K b i T₀) := by
  intro j k hne η he
  induction he using Submodule.span_induction with
  | mem _ h' =>
    obtain ⟨φ,r,s,rfl⟩ := h'
    change ((2:ℂ)^n)⁻¹ * T₀ (extend h a C K b i _ _) = 0
    by_cases hd : j+k = (n-1)*2
    · have hm : (j+1,k+1) ≠ (n,n) := by
        intro e
        obtain ⟨e₁,e₂⟩ := Prod.mk.inj e
        exact hne (Prod.ext (by omega) (by omega))
      rw [ht.pure.2 j k hd hm _ (typed h a C K b i φ r s),mul_zero]
    rw [wrong_degree _ _ _ _ _ _ hd,map_zero,mul_zero]
  | add _ _ _ _ hx hy => rw [map_add,hx,hy,zero_add]
  | smul _ _ _ hx => rw [map_smul,hx,smul_zero]
  | zero => exact map_zero _

end Localized

end Siu

end AnalyticGeometry

end ANNS.ChapterIII.ComplexGeometry
