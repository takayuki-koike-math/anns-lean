module

public import ANNS.ChapterIII.SurfaceLocusFactor

/-! # ANNS III.2.71–72. Comparing the residual bounds after pullback -/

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
open Modification LocalCoordinates Cartier Cartier.Pullback LocalEquation
open QuotientCoherence (germAt)
open IsLocalRing PointBlowup PointPrincipal
open scoped ENat
open ANNS.ChapterIII.Coherence
variable {A B : Type} [CommRing A] [CommRing B] [IsLocalRing A] [IsLocalRing B]
    {n m k : ℕ} {I : DefiningIdeal R} {x : R.space} {W : Set R.space}
    {U V : Opens R.space} {Q : Ideal A} {J : Ideal B}

omit [IsLocalRing A] [IsLocalRing B] in
theorem colength_image (f : A →+* B) (hf : Function.Surjective f) (Q : Ideal A) :
    Order.coheight (Ideal.map f Q) ≤ Order.coheight Q := by
  let g : Set.Ici (Ideal.map f Q) → Set.Ici Q :=
    fun D => ⟨Ideal.comap f D.val,Ideal.map_le_iff_le_comap.mp D.property⟩
  have hg : StrictMono g := by
    intro D L h
    exact lt_of_le_not_ge (show g D ≤ g L from Ideal.comap_mono (show D.val ≤ L.val from h.le))
      (fun e => h.not_ge ((Ideal.comap_le_comap_iff_of_surjective f hf _ _).mp e))
  rw [← WithBot.coe_le_coe,Order.coheight_eq_krullDim_Ici,Order.coheight_eq_krullDim_Ici]
  exact Order.krullDim_le_of_strictMono g hg

theorem Bound.map (h : Bound Q n) (f : A →+* B) (hf : Function.Surjective f) :
    Bound (Ideal.map f Q) n := by
  obtain ⟨a,D,he,hd,hb⟩ := h
  refine ⟨f a,Ideal.map f D,?_,?_,(colength_image f hf D).trans hb⟩
  · rw [he,Ideal.map_mul,Ideal.map_span,image_singleton]
  rw [← map_maximalIdeal_of_surjective f hf]
  exact (Ideal.map_mono hd).trans (Ideal.map_radical_le f)

theorem Bound.step [IsNoetherianRing A] [IsDomain B]
    (h : Bound Q (n+1)) {f : A →+* B} (hf : HasChart f) : Bound (Ideal.map f Q) n := by
  obtain ⟨a,D,he,hd,hb⟩ := h
  rw [he,Ideal.map_mul,Ideal.map_span,image_singleton]
  by_cases ht : D = ⊤
  · rw [ht,Ideal.map_top,Ideal.mul_top]
    exact Bound.of_principal ⟨⟨_,rfl⟩⟩ n
  obtain ⟨x,y,s,t,c⟩ := hf
  obtain ⟨m,ho⟩ := c.order hd
  rw [Nat.cast_add,Nat.cast_one] at hb
  refine ⟨f a * s ^ m,_,?_,c.isolated ho hd,c.next_bound ho ht hd hb⟩
  rw [c.factor ho,← mul_assoc,Ideal.span_singleton_mul_span_singleton]

theorem Bound.extend (i : T ⟶ R) [LocallyRingedSpace.IsOpenImmersion i.val]
    (y : T.space) (h : Bound (I.atPoint (i.val.base y)) n) :
    Bound ((extendIdeal i I).atPoint y) n := by
  rw [extended_stalk]
  exact h.map (sharp i y) (openStalk i y).surjective

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.SurfaceDescent
