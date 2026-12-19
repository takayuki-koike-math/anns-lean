module

public import ANNS.ChapterIII.GenericOnPrime

/-! # ANNS III.2.103. A closed condition holding generically holds along the whole prime -/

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

open Branches Dimension AnalyticGeometry.Codimension
open Weil (Component)
open Atlas.Potential
open scoped ENat

variable {h : IsComplexManifold R} {a : h.chart.atlas.Pure n} {c b : ℝ}
    {P Q : Component R} {S T₀ : Global h.chart.atlas}

theorem Generic.closed {E : Set R.space} (hf : Generic R P (fun x ↦ x ∈ E))
    (h : IsComplexSpace R) (hc : IsClosed E) : P.val ⊆ E := by
  have hd : Dense ((Subtype.val : P.val → R.space) ⁻¹' E) := hf.dense h
  have hv := hc.preimage (continuous_subtypeVal (p := fun x ↦ x ∈ P.val))
  intro x hx
  have ht := hd ⟨x,hx⟩
  rw [hv.closure_eq] at ht
  exact ht

end Siu

end AnalyticGeometry

end ANNS.ChapterIII.ComplexGeometry
