module

public import ANNS.ChapterIII.PositiveCurrentCone

/-! # ANNS III.2.103. A weak sum controls each of its finite subsums in the cone of positive currents -/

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

theorem WeakSum.tail (hs : WeakSum F w V₀) (hf : Terms h a C K F)
    (hn : 0 < n) (hw : ∀ P,0 ≤ w P) : Below F w V₀ := by
  intro J
  let H (I : Finset (Component R)) := partialSum F w I - partialSum F w J
  apply positive_limit (G := H) (l := atTop) (fun f ↦ (hs.tendsto f).sub_const _)
  filter_upwards [eventually_ge_atTop J] with I hi
  have he : H I = partialSum F w (I \ J) := by
    apply sub_eq_iff_eq_add.mpr
    exact (Finset.sum_sdiff hi).symm
  rw [he]
  exact positive_sum hn hf hw _

theorem WeakSum.below (hs : WeakSum F w (U₀ - V₀)) (hf : Terms h a C K F)
    (hn : 0 < n) (hw : ∀ P,0 ≤ w P) (hv : Positive h a C K V₀) :
    Below F w U₀ := by
  intro J
  have ht := (hs.tail hf hn hw J).add hv
  rw [sub_right_comm,sub_add_cancel] at ht
  exact ht

theorem Below.one (hb : Below F w U₀) (P : Component R) :
    Positive h a C K (U₀ - (w P : ℂ) • F.term P) := by
  have ht := hb {P}
  rw [partialSum,Finset.sum_singleton] at ht
  exact ht

end Siu

end AnalyticGeometry

end ANNS.ChapterIII.ComplexGeometry
