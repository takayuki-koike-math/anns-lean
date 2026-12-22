module

public import ANNS.ChapterIII.SurfaceDescentFinite

/-! # ANNS III.2.71–72. Dividing out an exceptional equation -/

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

/-- The residual ideal after removing a common factor. -/
def residual (D : Ideal B) (u : B) : Ideal B where
  carrier := {b | u * b ∈ D}
  zero_mem' := by simp
  add_mem' := by
    intro b c hb hc
    change u * (b + c) ∈ D
    rw [mul_add]
    exact D.add_mem hb hc
  smul_mem' := by
    intro r b hb
    change u * (r * b) ∈ D
    rw [mul_left_comm]
    exact D.mul_mem_left r hb

theorem mem_residual {D : Ideal B} {b : B} : b ∈ residual D u ↔ u * b ∈ D := Iff.rfl

theorem split_factor {D : Ideal B} (h : D ≤ Ideal.span {u}) :
    D = Ideal.span {u} * residual D u := by
  refine le_antisymm ?_ (Ideal.span_singleton_mul_le_iff.mpr fun _ hz => hz)
  intro z hz
  obtain ⟨b,rfl⟩ := Ideal.mem_span_singleton.mp (h hz)
  exact Ideal.mem_span_singleton_mul.mpr ⟨b,hz,rfl⟩

/-- Elements upstairs, multiplied by the exceptional equation, descend modulo
the transform of the ideal. -/
def Lifts (f : A →+* B) (u : B) (J : Ideal B) : Prop :=
  ∀ b : B, ∃ a : A, ∃ c ∈ J, u * b = f a + u * c

/-- Contraction after reintroducing the exceptional factor reflects inclusions. -/
theorem reflects [IsDomain B] (hn : u ≠ 0) (hl : Lifts f u J)
    {K L : Ideal B} (hK : J ≤ K) (hL : J ≤ L)
    (h : Ideal.comap f (Ideal.span {u} * K) ≤ Ideal.comap f (Ideal.span {u} * L)) :
    K ≤ L := by
  intro b hb
  obtain ⟨a,c,hc,he⟩ := hl b
  have ha : f a ∈ Ideal.span {u} * K :=
    Ideal.mem_span_singleton_mul.mpr
      ⟨b - c,K.sub_mem hb (hK hc),by rw [mul_sub,he,add_sub_cancel_right]⟩
  obtain ⟨d,hd,hd'⟩ := Ideal.mem_span_singleton_mul.mp
    (show f a ∈ Ideal.span {u} * L from h (show a ∈ Ideal.comap f (Ideal.span {u} * K) from ha))
  have eq : b = d + c := mul_left_cancel₀ hn (by rw [mul_add,he,hd'])
  rw [eq]
  exact L.add_mem hd (hL hc)

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.SurfaceDescent
