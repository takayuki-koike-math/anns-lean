module

public import ANNS.ChapterIII.SurfaceDescentStep

/-! # ANNS III.2.71–72. The centred coordinates generate the maximal ideal -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 246000

namespace ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.SurfaceDescent

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite AlgebraicGeometry
open ANNS.ChapterII ANNS.ChapterII.Ringed LocRingSpC Filter Set
open scoped Topology Classical
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 7400
variable {C R T S L : LocRingSpC}
open Modification LocalCoordinates
open Cartier Cartier.Pullback LocalEquation Fractions
open QuotientCoherence (germAt)
open scoped nonZeroDivisors
open IsLocalRing ANNS.ChapterIII.ComplexTangent PointBlowup
open scoped ENat LinearAlgebra.Projectivization
open PointPrincipal
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {M : Atlas X} {N : Atlas Y} {p : X} {q : Y} {n m k : ℕ}

open scoped Weierstrass

theorem coordinate_span (c : Center M p n) :
    maximalIdeal (LocalRing M.object p) = Ideal.span (range (coordinate c)) := by
  let e := chartEquiv c
  let : IsLocalHom e.toRingHom := IsLocalHom.of_surjective e.toRingHom e.surjective
  have hs : Ideal.map e.toRingHom (Ideal.span (range (coordinate c))) =
      maximalIdeal (Oka.HolGerm (H (n + 1))) := by
    rw [Ideal.map_span,← Set.range_comp,Weierstrass.maximal_eq_coordinates
      (ContinuousLinearEquiv.refl ℂ (H (n + 1)))]
    apply congrArg (fun f ↦ Ideal.span (Set.range f))
    funext j
    change (chartProbe c).probe (coordinate c j) = _
    rw [coordinate_value]
    apply Subtype.ext
    apply Germ.coe_eq.mpr
    exact Eventually.of_forall fun z => by
      change z j = (z - 0) j
      rw [sub_zero]
  rw [← (Ideal.span (range (coordinate c))).comap_map_of_bijective
    e.toRingHom e.bijective,hs,maximalIdeal_comap]

theorem coordinate_pair (c : Center M p 1) (i : Fin 2) :
    maximalIdeal (LocalRing M.object p) =
      Ideal.span {coordinate c i, coordinate c (i.succAbove 0)} := by
  rw [coordinate_span c]
  congr 1
  ext z
  constructor
  · rintro ⟨j,rfl⟩
    by_cases h : j = i
    · exact Or.inl (congrArg (coordinate c) h)
    obtain ⟨a,rfl⟩ := Fin.exists_succAbove_eq h
    exact Or.inr (congrArg (coordinate c) (congrArg i.succAbove (Subsingleton.elim a 0)))
  · rintro (rfl | h)
    · exact ⟨_,rfl⟩
    rw [Set.mem_singleton_iff] at h
    exact ⟨_,h.symm⟩

theorem coordinate_nonzero (c : Center M p n) (i : Fin (n+1)) : coordinate c i ≠ 0 := by
  intro he
  have h := radial_coordinate c 1 (v := fun _ => 1) (j := i) one_ne_zero
  rw [he,pow_one,map_zero] at h
  have h' := ANNS.ChapterIII.VanishingOrder.le_pointOrder_iff.mp
    (ANNS.ChapterIII.VanishingOrder.le_pointOrder.mpr
      ((maximalIdeal (Oka.HolGerm (H (n+1))) ^ 2).zero_mem)) (fun _ => 1)
  rw [h] at h'
  norm_num at h'

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.SurfaceDescent
