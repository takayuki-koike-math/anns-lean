module

public import ANNS.ChapterIII.RowPositiveGlobal
public import ANNS.ChapterIII.SinglePrimeBound

/-! # ANNS III.2.103. Sharp removal of a single prime proved with no analytic-locus input -/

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


variable {h a C K}
    {F G : Family h a C K ((n-1)*2)} {w v : Component R → ℝ}
    {U₀ V₀ W₀ : Current h a C K} {P Q : Component R}
variable {S S' : Global h.chart.atlas} {c : ℝ}


theorem remove_strict (hn : 0 < n)
    (hu : Positive h a C K U₀) (hs : Represents h a C K U₀ S)
    (ht : IsIntegral h a C K P.val (n-1) W₀) (hc : 0 ≤ c)
    (hl : c < divisorial h S P) :
    Positive h a C K (U₀ - (c:ℂ) • W₀) :=
  ⟨hu.closed.sub_smul ht.closed _,pure_sub_smul hu (positive_integral hn ht) _,
    (hs.removed_rows hn ht hc hl).positive hn⟩

/-- Single-hypersurface subtraction up to and including the infimum. -/
theorem removal (h : IsComplexManifold R) (a : h.chart.atlas.Pure n)
    (C : Centers h a) (K : CompactExhaustion R.space) (hn : 0 < n) :
    SingleRemoval h a C K := by
  intro T S hu hs P H ht
  rcases (divisorial_nonneg h a hn S P).eq_or_lt with hz|hp
  · rw [← hz,Complex.ofReal_zero,zero_smul ℂ H,sub_zero]
    exact hu
  let w := divisorial h S P
  apply positive_limit (l := 𝓝[<] w) (G := fun c : ℝ ↦ T - (c:ℂ) • H)
  · intro f
    exact (show Continuous (fun c : ℝ ↦ T f - (c:ℂ) * H f) by fun_prop).continuousWithinAt
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (lt_mem_nhds hp)]
    with c hc hc'
  exact remove_strict hn hu hs ht (show 0 < c from hc').le hc

theorem removable_iff (hn : 0 < n) (hl : LocalPotentials h a C K)
    (hu : Positive h a C K U₀) (hs : Represents h a C K U₀ S)
    (ht : IsIntegral h a C K P.val (n-1) W₀) (hc : 0 ≤ c) :
    Positive h a C K (U₀ - (c:ℂ) • W₀) ↔ c ≤ divisorial h S P := by
  refine ⟨prime_bound hl hn _ _ hu hs _ _ ht _ hc,?_⟩
  intro he
  rcases he.eq_or_lt with rfl|hle
  · exact removal h a C K hn _ _ hu hs _ _ ht
  exact remove_strict hn hu hs ht hc hle

end Siu

end AnalyticGeometry

end ANNS.ChapterIII.ComplexGeometry
