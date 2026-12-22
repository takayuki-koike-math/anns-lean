module

public import ANNS.ChapterIII.SurfaceContactWeight

/-! # ANNS III.2.71–72. Strict drop of contact for each remaining nontransverse intersection -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 246000

namespace ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.SurfaceDescent.Curve

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite AlgebraicGeometry
open ANNS.ChapterII ANNS.ChapterII.Ringed LocRingSpC Filter Set
open scoped Topology Classical
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 7400
open scoped ENat
open IsLocalRing
variable {A B : Type} [CommRing A] [CommRing B] {a b x y z : A} {s t v w u : B}
  {f : A →+* B} {J K : Ideal A} {m n k : ℕ}
variable [IsLocalRing A] [IsLocalRing B]

variable {β : ℂ →+* B}

theorem linear_up (hf : HasFrame β) (hs : s ∈ maximalIdeal B)
    (hm : maximalIdeal B ≤ Ideal.span {s,w}) : w ∉ maximalIdeal B ^ 2 := by
  intro hw
  obtain ⟨d⟩ := hf.pair (le_antisymm hm (pair_le hs
    (Ideal.pow_le_self (by decide : 2 ≠ 0) hw)))
  have he := d.dy.estimate (n := 1) hw
  rw [d.yy,pow_one] at he
  exact (show ¬ IsUnit (1 : B) from he) isUnit_one

theorem contact_drop [IsDomain B] (h : HasChart f) (hβ : HasFrame β)
    (hs : Ideal.map f (maximalIdeal A) = Ideal.span {s}) (hp : Prime s)
    (ha : a ∈ maximalIdeal A) (hn : a ∉ maximalIdeal A ^ 2)
    (hb : b ∈ maximalIdeal A) (hi : maximalIdeal A ≤ (Ideal.span {a,b}).radical)
    (he : f a = s*w) (he' : f b = s*v) (hm : maximalIdeal B ≤ Ideal.span {s,w})
    (ht : ¬ maximalIdeal B ≤ boundaryPair s w v) :
    contact (boundaryPair s w v) (Ideal.span {s*v}).radical + 1 ≤
      contact (Ideal.span {a,b}) (Ideal.span {b}) := by
  obtain ⟨hl,hl',hd⟩ := boundary_drop h hβ hs hp ha hn hb hi he he' hm ht
  unfold contact
  rw [Ideal.span_singleton_le_iff_mem]
  exact weight_drop hl hl' hd

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.SurfaceDescent.Curve
