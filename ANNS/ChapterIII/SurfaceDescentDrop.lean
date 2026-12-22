module

public import ANNS.ChapterIII.SurfaceDescentResidual

/-! # ANNS III.2.71–72. Contracting an ideal chain and adding one step -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1100000
set_option synthInstance.maxHeartbeats 246000

namespace ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.SurfaceDescent

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite AlgebraicGeometry
open ANNS.ChapterII ANNS.ChapterII.Ringed LocRingSpC Filter Set
open scoped Topology Classical
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 7400
variable {C R T S L : LocRingSpC}
open scoped ENat
open IsLocalRing
variable {A B : Type} [CommRing A] [CommRing B] {n m k : ℕ}
    {Q : Ideal A} {J : Ideal B}
variable {f : A →+* B} {u s t : B} {x y : A}

theorem colength_drop [IsDomain B] (hn : u ≠ 0) (hu : ¬ IsUnit u)
    (hq : Ideal.map f Q ≤ Ideal.span {u} * J) (hl : Lifts f u J) :
    Order.coheight J + 1 ≤ Order.coheight Q := by
  let g : Set.Ici J → Set.Ici Q := fun K =>
    ⟨Ideal.comap f (Ideal.span {u} * K.val),
      Ideal.map_le_iff_le_comap.mp (hq.trans (Ideal.mul_mono le_rfl K.property))⟩
  apply drop_of_strict g
  · intro K L h
    exact lt_of_le_not_ge
      (show g K ≤ g L from
        Ideal.comap_mono (Ideal.mul_mono le_rfl (show K.val ≤ L.val from h.le)))
      (fun he => h.not_ge (reflects hn hl L.property K.property he))
  · intro K
    refine lt_top_iff_ne_top.mpr ?_
    intro he
    have ht : (1 : A) ∈ (g K).val := by rw [he]; trivial
    have hm : f 1 ∈ Ideal.span {u} * K.val := ht
    rw [map_one] at hm
    exact hu (isUnit_of_dvd_one (Ideal.mem_span_singleton.mp (Ideal.mul_le_left hm)))

theorem length_drop [IsDomain B] (hn : u ≠ 0) (hu : ¬ IsUnit u)
    (hq : Ideal.map f Q ≤ Ideal.span {u} * J) (hl : Lifts f u J) :
    Module.length B (B ⧸ J) + 1 ≤ Module.length A (A ⧸ Q) := by
  rw [quotient_length,quotient_length]
  exact colength_drop hn hu hq hl

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.SurfaceDescent
