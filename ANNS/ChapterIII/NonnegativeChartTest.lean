module

public import ANNS.ChapterIII.TestChartLift
public import ANNS.ChapterIII.FullRankRows
public import ANNS.ChapterIII.StrongRowCoordinates

/-! # ANNS III.2.103. Positive evaluations of chart fields and passage to a perturbation limit -/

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

def Accepted (T : Current h a C K) (q : R.space) (u : H n → FormValue n) :=
  ∃ f : FormTest h a C K,Writes h a C K q f u ∧ 0 ≤ T f


variable {h a C K} {q : R.space} {f g : FormTest h a C K}
    {u v : H n → FormValue n} {T₀ : Current h a C K} {Ω : Opens (H n)}

theorem Accepted.zero (T : Current h a C K) (q : R.space) : Accepted h a C K T q 0 :=
  ⟨0,Writes.zero h a C K q,le_of_eq (map_zero T).symm⟩

theorem Accepted.add (hu : Accepted h a C K T₀ q u) (hv : Accepted h a C K T₀ q v) :
    Accepted h a C K T₀ q (u+v) := by
  obtain ⟨f,hf,he⟩ := hu
  obtain ⟨g,hg,hh⟩ := hv
  exact ⟨f+g,hf.add hg,by rw [map_add]; exact add_nonneg he hh⟩

theorem Accepted.sum {ι : Type} [Fintype ι] (z : ι → H n → FormValue n)
    (hz : ∀ i,Accepted h a C K T₀ q (z i)) :
    Accepted h a C K T₀ q (∑ i,z i) := by
  suffices he : ∀ s : Finset ι,Accepted h a C K T₀ q (∑ i ∈ s,z i) from he _
  intro s
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact Accepted.zero _ _
  | @insert i s hi ih => rw [Finset.sum_insert hi]; exact (hz i).add ih

theorem Accepted.limit (hf : Writes h a C K q f u)
    (hv : Accepted h a C K T₀ q v)
    (he : ∀ ε : ℝ,0 < ε → Accepted h a C K T₀ q (u+ε • v)) :
    0 ≤ T₀ f := by
  obtain ⟨g,hg,_⟩ := hv
  have ht : Tendsto (fun ε : ℝ ↦ T₀ f + (ε:ℂ) • T₀ g) (𝓝[>] 0) (𝓝 (T₀ f)) := by
    simpa only [Complex.ofReal_zero,zero_smul,add_zero] using
      ((show Continuous (fun ε : ℝ ↦ T₀ f + (ε:ℂ) • T₀ g) by fun_prop).continuousWithinAt
        (s := Set.Ioi (0:ℝ)) (x := 0)).tendsto
  apply ge_of_tendsto ht
  filter_upwards [self_mem_nhdsWithin] with ε hε
  obtain ⟨w,hw,hw'⟩ := he ε hε
  rw [hw.unique (hf.add (hg.smul ε)),map_add,map_smul] at hw'
  exact hw'

end Siu

end AnalyticGeometry

end ANNS.ChapterIII.ComplexGeometry
