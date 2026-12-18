module

public import ANNS.ChapterIII.PushCoefficients

/-! # ANNS III.2.70. Formula (167) on the stated subgroup of strict transforms plus contracted components. -/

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

namespace Modification

open LocRingSpC

attribute [local instance] OpenLift.incl_open

variable {S L : LocRingSpC} {φ : T ⟶ R} {ψ : S ⟶ T}

open Components Dimension

open Cartier Cartier.Pullback

variable (h : IsComplexManifold R) (g : IsComplexManifold T)
    (f : Over φ A) (s : Small R A)

/-- Only strict transforms of downstairs primes and components contracted into A. -/
def pushDomain : AddSubgroup (Weil.Divisor T) where
  carrier := {G | ∀ Q, ¬ Exceptional φ A Q → Q ∉ range (liftPrime h g f s) → G.val Q = 0}
  zero_mem' _ _ _ := rfl
  add_mem' {G H} hg hh Q he hn := by
    change G.val Q + H.val Q = 0
    rw [hg Q he hn,hh Q he hn,zero_add]
  neg_mem' {G} hg Q he hn := by
    change -G.val Q = 0
    rw [hg Q he hn,neg_zero]

def pushforward : pushDomain h g f s →+ Weil.Divisor R :=
  (readBack h g f s).comp (pushDomain h g f s).subtype

theorem strict_mem (L : Weil.Divisor R) : strictDivisor h g f L ∈ pushDomain h g f s :=
  fun _ _ hn ↦ strict_else h g f s L hn

theorem total_mem (L : Weil.Divisor R) :
    transform h g (f.full g) L ∈ pushDomain h g f s :=
  fun Q he hn ↦ zero_off h g f s L Q he hn

theorem exceptional_mem {G : Weil.Divisor T} (he : Weil.support G ⊆ φ.val.base ⁻¹' A) :
    G ∈ pushDomain h g f s := by
  intro Q hq _
  by_contra hn
  exact hq (fun z hz ↦ he ⟨Q,hn,hz⟩)

theorem formula_167 (G : pushDomain h g f s) (P : Weil.Component R) :
    (pushforward h g f s G).val P = G.val.val (liftPrime h g f s P) := rfl

theorem push_total (L : Weil.Divisor R) :
    pushforward h g f s ⟨_,total_mem h g f s L⟩ = L :=
  read_total h g f s L

theorem decomposition (G : pushDomain h g f s) (L : Weil.Divisor R) :
    pushforward h g f s G = L ↔
      Weil.support (G.val - strictDivisor h g f L) ⊆ φ.val.base ⁻¹' A := by
  constructor
  · rintro rfl z ⟨Q,hq,hz⟩
    by_cases he : Exceptional φ A Q
    · exact he hz
    change G.val.val Q - (strictDivisor h g f (pushforward h g f s G)).val Q ≠ 0 at hq
    by_cases hn : Q ∈ range (liftPrime h g f s)
    · obtain ⟨P,rfl⟩ := hn
      rw [strict_at,formula_167,sub_self] at hq
      exact (hq rfl).elim
    rw [strict_else h g f s _ hn,G.property Q he hn,sub_self] at hq
    exact (hq rfl).elim
  intro he
  have hh := read_exceptional h g f s he
  rw [map_sub,read_strict,sub_eq_zero] at hh
  exact hh

end Modification

end AnalyticGeometry

end ANNS.ChapterIII.ComplexGeometry
