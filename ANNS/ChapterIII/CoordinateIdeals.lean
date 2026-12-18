module

public import ANNS.ChapterIII.DomainFunctions
public import ANNS.ChapterIII.DimensionReduction

/-! # ANNS III.2.43. Identification of the vanishing ideal and reduced local algebra on a domain -/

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

namespace Euclidean

open Atlas Oka.AnalyticSheaf
open scoped HolStalk

variable {p : D} {S Y : Set D} {W : Opens D}

abbrev ambient (S : Set D) : Set (H n) := Subtype.val '' S

theorem ideal_comap (p : D) (S : Set D) :
    germIdeal (model D) p (setGerm (model D) p S) =
      Ideal.comap (center p).toRingHom (Oka.Third.ideal (ambient S) p.val) := by
  rw [germIdeal_eq]
  apply Ideal.ext
  intro u
  obtain ⟨W,hw,s,rfl⟩ := (model D).space.presheaf.exists_germ_eq u
  change germAt (model D) hw s ∈ (vanishing (model D) S).atPoint p ↔
    center p (germAt (model D) hw s) ∈ Oka.Third.ideal (ambient S) p.val
  rw [vanishing_germ,atPoint,Oka.Third.mem_ideal,eventually_ambient p]
  constructor
  · intro h
    filter_upwards [h,W.isOpen.mem_nhds hw] with y hy hy' hS
    rw [value hy']
    exact hy hy' ((image_mem y).mp hS)
  intro h
  filter_upwards [h] with y hy hy' hS
  rw [← value hy']
  exact hy ((image_mem y).mpr hS)

theorem ideal_map (p : D) (S : Set D) :
    Oka.Third.ideal (ambient S) p.val =
      Ideal.map (center p).toRingHom (germIdeal (model D) p (setGerm (model D) p S)) := by
  rw [ideal_comap]
  exact (Ideal.map_comap_of_surjective (center p).toRingHom (center p).surjective _).symm

theorem prime_iff (p : D) (S : Set D) :
    (germIdeal (model D) p (setGerm (model D) p S)).IsPrime ↔
      (Oka.Third.ideal (ambient S) p.val).IsPrime := by
  constructor
  · intro h
    rw [ideal_map p S]
    exact Ideal.map_isPrime_of_surjective (f := (center p).toRingHom) (center p).surjective
      (by
        intro u hu
        have he : u = 0 := (center p).injective
          ((show center p u = 0 from hu).trans (map_zero _).symm)
        rw [he]
        exact Ideal.zero_mem _)
  intro h
  rw [ideal_comap]
  infer_instance

def reducedRing (p : D) (S : Set D) :
    (LocalRing (model D) p ⧸ germIdeal (model D) p (setGerm (model D) p S)) ≃+*
      Oka.Third.LocalRing (ambient S) p.val :=
  Ideal.quotientEquiv _ _ (center p) (ideal_map p S)

theorem dimension (p : D) (S : Set D) :
    Dimension.ofGerm (model D) p (setGerm (model D) p S) =
      ringKrullDim (Oka.Third.LocalRing (ambient S) p.val) :=
  ringKrullDim_eq_of_ringEquiv (reducedRing p S)

end Euclidean

end AnalyticGeometry

end ANNS.ChapterIII.ComplexGeometry
