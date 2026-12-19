module

public import ANNS.ChapterIII.DivisorActiveTerms

/-! # ANNS III.2.98. The current of a divisor as an intrinsically determined locally finite sum -/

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

namespace DivisorCurrent

open Weil (Divisor Component Effective meeting on_compact)
open ManifoldExteriorDerivative
open scoped BoundedContinuousFunction

variable {h a C K} {D : Divisor R} {F : Family h a C K ((n-1)*2)}

open scoped ComplexOrder

def IsDivisorIntegral (h : IsComplexManifold R) (a : h.chart.atlas.Pure n)
    (C : Centers h a) (K : CompactExhaustion R.space) (D : Divisor R)
    (T₀ : StrongDual ℂ (Test h a C K ((n-1)*2))) : Prop :=
  ∃ F,Active D F ∧ F.total D = T₀

theorem Active.isDivisorIntegral (hf : Active D F) :
    IsDivisorIntegral h a C K D (F.total D) := ⟨_,hf,rfl⟩

namespace IsDivisorIntegral

variable {T₀ U₀ : StrongDual ℂ (Test h a C K ((n-1)*2))}
    (ht : IsDivisorIntegral h a C K D T₀)

include ht

theorem unique (hu : IsDivisorIntegral h a C K D U₀) : T₀ = U₀ := by
  obtain ⟨F,hf,rfl⟩ := ht
  obtain ⟨G,hg,rfl⟩ := hu
  exact hf.unique hg

theorem closed : Closed h a C K ((n-1)*2) T₀ := by
  obtain ⟨F,hf,rfl⟩ := ht
  exact hf.closed

theorem support : supportedOn h a C K (Weil.support D) ((n-1)*2) T₀ := by
  obtain ⟨F,_,rfl⟩ := ht
  exact F.support_total D

theorem compact (hc : IsCompact (Weil.support D)) :
    compactSupport h a C K ((n-1)*2) T₀ := by
  obtain ⟨F,_,rfl⟩ := ht
  exact F.compact_total D hc

theorem bidegree (hn : 0 < n) : PureCurrent h a C K 1 1 ((n-1)*2) T₀ := by
  obtain ⟨F,hf,rfl⟩ := ht
  exact hf.bidegree hn

theorem measures :
    MeasureCoefficients h a C K (⋃ P,⋃ (_ : D.val P ≠ 0),regularPart R P.val)
      ((n-1)*2) T₀ := by
  obtain ⟨F,hf,rfl⟩ := ht
  exact hf.measures

theorem positive (hd : Effective D) : PositiveCurrent h a C K (n-1) T₀ := by
  obtain ⟨F,hf,rfl⟩ := ht
  exact hf.positive hd

theorem weak (hd : Effective D) (f : Test h a C K ((n-1)*2)) (he : Weak h a C (n-1) f.val) :
    0 ≤ T₀ f := by
  obtain ⟨F,hf,rfl⟩ := ht
  exact hf.weak hd f he

theorem finite_sum (hf : Active D F) (f : Test h a C K ((n-1)*2)) (hc : IsCompact A)
    (hs : supp h a C f.val ⊆ A) :
    T₀ f = ∑ P ∈ (on_compact D hc).toFinset,(D.val P : ℂ) * F.term P f := by
  rw [ht.unique hf.isDivisorIntegral]
  exact F.finite_sum D f hc hs

end IsDivisorIntegral

end DivisorCurrent

end Integration

end AnalyticGeometry

end ANNS.ChapterIII.ComplexGeometry
