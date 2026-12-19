module

public import ANNS.ChapterIII.PrimeIntegration

/-! # ANNS III.2.98. Only the prime components meeting the support of a test contribute -/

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

namespace Family

variable {h a C K} (F : Family h a C K k) (D : Divisor R)

def summand (f : Test h a C K k) (P : Component R) : ℂ :=
  (D.val P : ℂ) * F.term P f

def pairing (f : Test h a C K k) : ℂ := ∑' P,F.summand D f P

theorem summand_off (f : Test h a C K k) (hf : supp h a C f.val ⊆ A)
    {P : Component R} (hp : P ∉ meeting D A) : F.summand D f P = 0 := by
  by_cases hm : D.val P = 0
  · simp [summand,hm]
  apply mul_eq_zero_of_right
  apply F.support P f
  intro x hx
  exact field_off h a C f.val (fun hs ↦ hp ⟨hm,x,hx,hf hs⟩)

theorem hasSum_on (f : Test h a C K k) (hc : IsCompact A) (hf : supp h a C f.val ⊆ A) :
    HasSum (F.summand D f) (∑ P ∈ (on_compact D hc).toFinset,F.summand D f P) := by
  apply hasSum_sum_of_ne_finset_zero
  intro P hp
  exact F.summand_off D f hf (fun he ↦ hp ((on_compact D hc).mem_toFinset.mpr he))

theorem hasSum (f : Test h a C K k) : HasSum (F.summand D f) (F.pairing D f) :=
  (F.hasSum_on D f (carrier h a C K f).isCompact (Subset.refl _)).summable.hasSum

theorem sum_on (f : Test h a C K k) (hc : IsCompact A) (hf : supp h a C f.val ⊆ A) :
    F.pairing D f = ∑ P ∈ (on_compact D hc).toFinset,F.summand D f P :=
  (F.hasSum_on D f hc hf).tsum_eq

end Family

end DivisorCurrent

end Integration

end AnalyticGeometry

end ANNS.ChapterIII.ComplexGeometry
