module

public import ANNS.ChapterIII.RegularSlices

/-! # ANNS III.2.99. The locally finite slice formula for the actual integration current of a divisor -/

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

variable {h a C K} {q : R.space} {L : H n →L[ℂ] H (n-1)} {ψ : H n → ℂ} {D : Divisor R}

theorem counted_local {f : Test h a C K ((n-1)*2)} (hf : Horizontal h a C K q L ψ f)
    (D : Divisor R) (y : Model (n-1)) (x : R.space) :
    counted h a D q L ψ y x =
      ∑ P ∈ (on_compact D (carrier h a C K f).isCompact).toFinset,
        (D.val P : ℂ) * slicesOf h a P.val q L ψ y x := by
  apply tsum_eq_sum
  intro P hp
  by_cases e : D.val P = 0
  · simp [e]
  apply mul_eq_zero_of_right
  by_contra hn
  obtain ⟨⟨hr,hx⟩,_,hn⟩ := row_mem hn
  exact hp ((on_compact D (carrier h a C K f).isCompact).mem_toFinset.mpr
    ⟨e,x,SmoothLocus.regularPart_sub P.property.1 hr,hf.captures x hx hn⟩)

theorem DivisorCurrent.IsDivisorIntegral.slices {T₀ : StrongDual ℂ (Test h a C K ((n-1)*2))}
    (ht : IsDivisorIntegral h a C K D T₀) {f : Test h a C K ((n-1)*2)}
    (hf : Horizontal h a C K q L ψ f) : SumIntegral volume (counted h a D q L ψ) (T₀ f) := by
  obtain ⟨F,hF,rfl⟩ := ht
  rw [F.finite_sum D f (carrier h a C K f).isCompact (Subset.refl _)]
  let c := on_compact D (carrier h a C K f).isCompact
  have hi (P : Component R) (hp : P ∈ c.toFinset) :=
    ((hF.integral P (c.mem_toFinset.mp hp).1).slices hf).mul (D.val P : ℂ)
  exact (SumIntegral.sum c.toFinset hi).congr (Eventually.of_forall
    (fun y ↦ funext fun x ↦ (counted_local hf D y x).symm))

end Integration

end AnalyticGeometry

end ANNS.ChapterIII.ComplexGeometry
