module

public import ANNS.ChapterIII.DivisorPushforward

/-! # ANNS III.2.70. Successive strict transforms, total transforms and coefficient pushforward. -/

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

variable {E : Set T.space} {C : Set R.space} (l : IsComplexManifold S)
    (e : Over ψ E) (t : Small T E) (b : Over (ψ ≫ φ) C) (u : Small R C)
    (ha : A ⊆ C) (he : E ⊆ φ.val.base ⁻¹' C)
include ha he

theorem lift_comp (P : Weil.Component R) :
    liftPrime h l b u P = liftPrime g l e t (liftPrime h g f s P) := by
  apply Principal.prime_eq l
  apply closure_mono
  rintro z ⟨hz,hd⟩
  exact ⟨subset_closure ⟨hz,fun a ↦ hd (ha a)⟩,fun a ↦ hd (he a)⟩

theorem read_comp (G : Weil.Divisor S) :
    readBack h l b u G = readBack h g f s (readBack g l e t G) := by
  apply Weil.ext
  intro P
  rw [read_coeff,read_coeff,read_coeff,lift_comp h g f s l e t b u ha he]

include s t u in
theorem strict_comp (L : Weil.Divisor R) :
    strictDivisor h l b L = strictDivisor g l e (strictDivisor h g f L) := by
  apply Weil.ext
  intro Q
  by_cases hn : Q ∈ Set.range (liftPrime h l b u)
  · obtain ⟨P,rfl⟩ := hn
    rw [strict_at,lift_comp h g f s l e t b u ha he,strict_at,strict_at]
  rw [strict_else h l b u _ hn]
  by_cases hv : Q ∈ Set.range (liftPrime g l e t)
  · obtain ⟨P,rfl⟩ := hv
    rw [strict_at]
    symm
    apply strict_else h g f s
    rintro ⟨H,rfl⟩
    exact hn ⟨H,lift_comp h g f s l e t b u ha he H⟩
  exact (strict_else g l e t _ hv).symm

end Modification

end AnalyticGeometry

end ANNS.ChapterIII.ComplexGeometry
