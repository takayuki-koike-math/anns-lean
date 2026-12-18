module

public import ANNS.ChapterIII.StrictDivisors

/-! # ANNS III.2.70. Local finiteness of coefficients downstairs by compact inverse images and properness. -/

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

theorem admissible_push (G : Weil.Divisor T) :
    Weil.Admissible (fun P ↦ G.val (liftPrime h g f s P)) := by
  let := remark_2_30 f.target
  intro p
  obtain ⟨K,hK,hp⟩ := exists_compact_mem_nhds p
  have hf := Weil.on_compact G (f.proper.isCompact_preimage hK)
  refine ⟨K,hp,(hf.preimage (lift_injective h g f s).injOn).subset ?_⟩
  rintro P ⟨hn,x,hx,hk⟩
  obtain ⟨y,hy,rfl⟩ := (lift_image h g f s P).ge hx
  exact ⟨hn,y,hy,hk⟩

/-- Record the coefficients of strict transforms. This map is used as the
divisor pushforward for the class specified before (167). -/
def readBack : Weil.Divisor T →+ Weil.Divisor R where
  toFun G := ⟨_,admissible_push h g f s G⟩
  map_zero' := Weil.ext fun _ ↦ rfl
  map_add' _ _ := Weil.ext fun _ ↦ rfl

theorem read_coeff (G : Weil.Divisor T) (P : Weil.Component R) :
    (readBack h g f s G).val P = G.val (liftPrime h g f s P) := rfl

theorem read_total (L : Weil.Divisor R) :
    readBack h g f s (transform h g (f.full g) L) = L :=
  Weil.ext (lift_coeff h g f s L)

theorem read_strict (L : Weil.Divisor R) :
    readBack h g f s (strictDivisor h g f L) = L :=
  Weil.ext (strict_at h g f s L)

theorem read_exceptional {G : Weil.Divisor T} (he : Weil.support G ⊆ φ.val.base ⁻¹' A) :
    readBack h g f s G = 0 := by
  apply Weil.ext
  intro P
  change G.val (liftPrime h g f s P) = 0
  by_contra hn
  exact lift_nonexceptional h g f s P (fun z hz ↦ he ⟨_,hn,hz⟩)

theorem read_add (L : Weil.Divisor R) {G : Weil.Divisor T}
    (he : Weil.support G ⊆ φ.val.base ⁻¹' A) :
    readBack h g f s (strictDivisor h g f L + G) = L := by
  rw [map_add,read_strict,read_exceptional h g f s he,add_zero]

end Modification

end AnalyticGeometry

end ANNS.ChapterIII.ComplexGeometry
