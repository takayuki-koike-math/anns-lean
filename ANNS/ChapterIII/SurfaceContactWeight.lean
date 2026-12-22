module

public import ANNS.ChapterIII.SurfaceContactDrop

/-! # ANNS III.2.71–72. An integer weight for resolving contact with the boundary -/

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

/-- Twice the intersection multiplicity, with one extra unit at a smooth
boundary point. Used only where the two curves fail to be transverse. -/
def weight (r : ℕ∞) (singular : Prop) : ℕ∞ :=
  r + r + if singular then 0 else 1

theorem weight_le {P Q : Prop} {r s : ℕ∞} (h : s ≤ r) (he : P → Q) :
    weight s Q ≤ weight r P := by
  apply add_le_add (add_le_add h h)
  by_cases hp : P
  · simp only [hp,he hp,ite_true,le_refl]
  simp only [hp,ite_false]
  split <;> simp

theorem weight_drop {P Q : Prop} {r s : ℕ∞}
    (h : s ≤ r) (hp : P → s + 1 ≤ r) (hq : ¬ P → Q) :
    weight s Q + 1 ≤ weight r P := by
  by_cases he : P
  · have he' := hp he
    have hb : (if Q then 0 else 1 : ℕ∞) ≤ 1 := by split <;> simp
    simp only [weight,he,ite_true,add_zero]
    calc
      _ ≤ s + s + 1 + 1 := add_le_add_left (add_le_add_right hb _) _
      _ = s + 1 + (s + 1) := by ac_rfl
      _ ≤ _ := add_le_add he' he'
  simp only [weight,he,hq he,ite_false,ite_true,add_zero]
  exact add_le_add_left (add_le_add h h) _

theorem weight_finite {r : ℕ∞} (h : r < ⊤) (P : Prop) : weight r P < ⊤ := by
  have he := h.ne
  apply lt_top_iff_ne_top.mpr
  unfold weight
  split <;> simp [he]

def contact (J K : Ideal A) : ℕ∞ :=
  weight (Order.coheight J) (K ≤ maximalIdeal A ^ 2)

theorem contact_map (f : A →+* B) (hf : Function.Surjective f) (J K : Ideal A) :
    contact (Ideal.map f J) (Ideal.map f K) ≤ contact J K := by
  apply weight_le (colength_image f hf J)
  intro h
  rw [← map_maximalIdeal_of_surjective f hf,← Ideal.map_pow]
  exact Ideal.map_mono h

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.SurfaceDescent.Curve
