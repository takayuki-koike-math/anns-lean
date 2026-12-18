module

public import ANNS.ChapterIII.OrderProduct

/-! # ANNS III.2.62. Unit invariance and a transverse disc test -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 240000

namespace ANNS.ChapterIII.VanishingOrder

open Oka (HolGerm)
open Oka.HolGerm Oka.Grauert.Cut Filter Set
open scoped Topology Classical ENat

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {ι : Type} [Fintype ι] {n m k : ℕ} {a b : HolGerm E}

open scoped Weierstrass

theorem order_associated {S : Type*} [CommRing S] {x y : S}
    (I : Ideal S) (h : Associated x y) : order I x = order I y := by
  apply ENat.eq_of_forall_natCast_le_iff
  intro k
  rw [le_order,le_order]
  exact ⟨fun hx ↦ (I ^ k).mem_of_dvd h.dvd hx,fun hy ↦ (I ^ k).mem_of_dvd h.symm.dvd hy⟩

theorem pointOrder_associated {S : Type*} [CommRing S] [IsLocalRing S] {x y : S}
    (h : Associated x y) : pointOrder x = pointOrder y := order_associated _ h

theorem pointOrder_zero {S : Type*} [CommRing S] [IsLocalRing S] {x : S} :
    pointOrder x = 0 ↔ IsUnit x := by
  rw [← not_iff_not]
  change pointOrder x ≠ 0 ↔ _
  rw [← pos_iff_ne_zero,← Order.one_le_iff_pos,← Nat.cast_one (R := ℕ∞),
    le_pointOrder,pow_one]
  rfl

theorem disc_test {S : Type} [CommRing S] {x t : S} (d : S →+* HolGerm ℂ)
    (h : Associated x (t ^ k)) (ht : pointOrder (d t) = 1) :
    pointOrder (d x) = k := by
  rw [pointOrder_associated (h.map d),map_pow,germ_pow,ht,nsmul_one]

end ANNS.ChapterIII.VanishingOrder
