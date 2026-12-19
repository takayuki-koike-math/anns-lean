module

public import ANNS.ChapterIII.PositiveSimpleRows
public import ANNS.ChapterIII.PositiveFieldTesting

/-! # ANNS III.2.103. Row nonnegativity extends to variable smooth tests on a single coordinate domain -/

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

open Plurisubharmonic.Representation Integration.Lelong
open Bidegree (StrongAt)
open Bidegree.Frame


variable {h a C K} {q : R.space} {f g : FormTest h a C K}
    {u v : H n → FormValue n} {T₀ : Current h a C K} {Ω : Opens (H n)}

theorem RowPositive.constants (hr : RowPositive h a C K T₀ q Ω) (hn : 0 < n)
    (hi : Ω ≤ domain h a q) :
    ScalarTests Ω (strongValues (n-1) n) (Accepted h a C K T₀ q) := by
  refine ⟨Accepted.zero _ _,fun he hh ↦ he.add hh,?_⟩
  rintro φ hp w ⟨r,⟨k,t,A,ht,rfl⟩,rfl⟩
  let G (i : Fin k) (z : H n) :=
    φ z • (t i:ℂ) • realize ((n-1)*2) (Bidegree.test (Matrix.of (A i)))
  have hg := Accepted.sum G (fun i ↦ hr.simple hn hi φ hp _ _ (ht i))
  convert hg using 1
  funext z
  rw [map_sum,Finset.smul_sum,Finset.sum_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [map_smul]
  rfl

theorem RowPositive.fields (hr : RowPositive h a C K T₀ q Ω) (hn : 0 < n)
    (hi : Ω ≤ domain h a q)
    (φ : RTest Ω) (hp : ∀ z,0 ≤ φ z) (F : H n → FormValue n)
    (hF : ContDiffOn ℝ ∞ F Ω) (hs : ∀ z ∈ Ω,F z ∈ strongValues (n-1) n)
    (hf : Writes h a C K q f (fun z ↦ φ z • F z)) : 0 ≤ T₀ f := by
  obtain ⟨b⟩ := strong_coordinates (n-1) n
  have ht := hr.constants hn hi
  exact Accepted.limit hf (ht.bias b φ hp) (fun _ hε ↦ ht.perturb b hF hs φ hp hε)

end Siu

end AnalyticGeometry

end ANNS.ChapterIII.ComplexGeometry
