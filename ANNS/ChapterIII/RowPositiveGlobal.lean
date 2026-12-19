module

public import ANNS.ChapterIII.PositiveWeightedChart

/-! # ANNS III.2.103. Testing positivity by all local constant rows suffices for arbitrary strongly positive forms -/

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

theorem LocallyRowPositive.positive (hr : LocallyRowPositive h a C K T₀) (hn : 0 < n) :
    PositiveCurrent h a C K (n-1) T₀ := by
  let := h.hausdorff
  let := a.charted
  let := a.real ∞
  let := h.countable
  let := ChartedSpace.locallyCompactSpace (H n) R.space
  intro f hf
  choose V hv hs using hr
  let D (x : R.space) := (a.coord x).source ∩ (V x : Set R.space)
  have ho (x) : IsOpen (D x) := (a.coord x).open_source.inter (V x).isOpen
  obtain ⟨Q,hQ⟩ := partition_nonnegative (E := H n) (carrier h a C K f).isCompact ho
    (fun x _ ↦ mem_iUnion.mpr ⟨x,a.mem x,hv x⟩)
  choose g hg he using fun i : Q.Index ↦
    (hs (Q.chart i)).piece hn hf (w := Q.weight i) (Q.weight i).property
      (Q.compact i) (Q.subordinate i) (hQ i)
  have hh : (∑ i,g i) = f := by
    apply point_ext h a C K
    intro x
    rw [map_sum]
    simp only [he,← Finset.sum_smul]
    by_cases hx : x ∈ carrier h a C K f
    · rw [Q.sum_eq_one _ hx]
      exact one_smul ℝ (pointLM h a C K _ x f)
    have hz : pointLM h a C K _ x f = 0 := atPoint_zero h a C (field_off h a C f.val hx)
    rw [hz]
    apply ContinuousAlternatingMap.ext
    intro v
    change (∑ i,Q.weight i x) • (0:ℂ) = 0
    exact smul_zero _
  rw [← hh,map_sum]
  exact Finset.sum_nonneg (fun i _ ↦ hg i)

end Siu

end AnalyticGeometry

end ANNS.ChapterIII.ComplexGeometry
