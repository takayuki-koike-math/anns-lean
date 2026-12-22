module

public import ANNS.ChapterIII.SystemTaylorEstimate
public import ANNS.ChapterIII.SectionLelong

/-! # ANNS III.2.104. Local sections, nonzero germs and logarithmic potentials -/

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

open Source
open scoped ComplexOrder

variable (h : IsComplexManifold R) (a : h.chart.atlas.Pure n)
    (C : Centers h a) (K : CompactExhaustion R.space)

open Slicing Atlas.Paired MeasureTheory DivisorCurrent
open Weil (Component Divisor meeting on_compact)

namespace Lelong

open Atlas VanishingOrder Along LocalEquation
open Oka (HolGerm)
open scoped Weierstrass

open Principal ManifoldExteriorDerivative Plurisubharmonic Plurisubharmonic.Representation

open Plurisubharmonic.LelongNumber
variable {h a C K} {f : Sections R.space ⊤} {q : R.space}

variable {ι κ : Type} [Fintype ι] [Fintype κ]
    {s : ι → Sections R.space U} {v : ι → R.space → ℂ}

/-- Compatibility of scalar functions with the sections of the analytic structure sheaf. -/
def SystemValues (s : ι → Sections R.space U) (v : ι → R.space → ℂ) :=
  ∀ i,∀ z : U,R.value z (s i) = v i z.val

def orderMin (s : ι → Sections R.space U) (hx : x ∈ U) : ℕ∞ :=
  ⨅ i,pointOrder (germAt R hx (s i))

omit [Fintype ι] in
theorem SystemValues.chart (hs : SystemValues (R := R) s v) (hx : x ∈ U)
    (hy : x ∈ (a.coord q).source) :
    ∃ hg : ∀ i,AnalyticAt ℂ (v i ∘ (a.coord q).symm) (a.coord q x),
      ∀ i, pointOrder (Oka.germAt (v i ∘ (a.coord q).symm) (a.coord q x) (hg i)) =
        pointOrder (germAt R hx (s i)) := by
  choose hg he using fun i ↦ germ_in_chart (h := h) hy hx (hs i)
  exact ⟨hg,he⟩

theorem SystemValues.psh (hs : SystemValues (R := R) s v) (a : h.chart.atlas.Pure n) :
    h.chart.atlas.PshOn (system v) U := by
  intro x hx
  apply log_sum_at v
  intro i
  exact (Atlas.good_iff (a.admitted x) (a.mem x)).mpr
    ((hs.chart (h := h) hx (a.mem x)).choose i)

theorem SystemValues.closure (hs : SystemValues (R := R) s v) (a : h.chart.atlas.Pure n)
    (hx : x ∈ U) (hn : ∃ i,germAt R hx (s i) ≠ 0) :
    x ∈ _root_.closure {z | system v z ≠ ⊥} := by
  obtain ⟨i,hi⟩ := hn
  obtain ⟨e,he⟩ := in_chart (h := h) (a.mem x)
  obtain ⟨hg,hg'⟩ := he hx (s i) (v i) (hs i)
  rw [mem_closure_iff_frequently]
  by_contra hz
  apply hi
  apply e.injective
  rw [map_zero,hg']
  have ht : v i ∘ (a.coord x).symm =ᶠ[𝓝 (a.coord x x)] (fun _ ↦ 0) := by
    filter_upwards [((a.coord x).tendsto_symm (a.mem x)).eventually (not_frequently.mp hz)]
      with z hu
    exact (system_pole v _).mp (not_not.mp hu) i
  exact (Oka.germAt_eq_iff hg analyticAt_const).mpr ht

end Lelong

end Integration

end AnalyticGeometry

end ANNS.ChapterIII.ComplexGeometry
