module

public import ANNS.ChapterIII.SiuTheorem
public import ANNS.ChapterIII.LelongCurve

/-! # ANNS III.2.103. Analyticity on curves without Siu's theorem or resolution -/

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

open Branches
variable {h} {a : h.chart.atlas.Pure 1} {C : Centers h a} {K}
    {T : Current h a C K} {c : ℝ}

theorem curve_levels (a : h.chart.atlas.Pure 1)
    (S : Global h.chart.atlas) (hc : 0 < c) : AnalyticSubset R (level S c) := by
  apply analytic_all.mpr
  intro x
  obtain ⟨V,hv,hf⟩ := level_locally_finite a S hc x
  have he : setGerm R x (level S c) = setGerm R x (V ∩ level S c) := by
    apply setGerm_eq.mpr
    filter_upwards [hv] with y hy
    exact ⟨fun hp ↦ ⟨hy,hp⟩,And.right⟩
  rw [he]
  exact analytic_germ (finite_analytic (example_2_31_i h) hf) x

theorem curve_input (a : h.chart.atlas.Pure 1) (C : Centers h a)
    (K : CompactExhaustion R.space) : AnalyticInput h a C K :=
  fun _ S _ _ _ hq ↦ curve_levels (h := h) a S (Rat.cast_pos.mpr hq)

/-- On curves only the local potential theorem is needed. -/
theorem curve (hl : LocalPotentials h a C K) (hu : Positive h a C K T) :
    Result h a C K T :=
  on_curve hl (curve_input a C K) hu

end Siu

end AnalyticGeometry

end ANNS.ChapterIII.ComplexGeometry
