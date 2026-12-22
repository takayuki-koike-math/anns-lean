module

public import ANNS.ChapterIII.SurfaceDescentWeak

/-! # ANNS III.2.71–72. Strict colength descent for a point blowup on a surface -/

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
variable [IsLocalRing A] [IsLocalRing B]

namespace Chart

variable [IsDomain B]

theorem weak_lifts (h : Chart f x y s t) (ho : HasOrder Q m)
    (hq : maximalIdeal A ≤ Q.radical) : Lifts f (s ^ m) (weak f Q s m) := by
  obtain ⟨n,hn⟩ := h.transverse hq m
  exact h.lifts (h.along ho) hn

theorem drop (h : Chart f x y s t) (ho : HasOrder Q m)
    (hn : Q ≠ ⊤) (hq : maximalIdeal A ≤ Q.radical) :
    Order.coheight (weak f Q s m) + 1 ≤ Order.coheight Q := by
  have hs : ¬ IsUnit (s ^ m) := (maximalIdeal B).pow_mem_of_mem h.s_mem m (ho.pos hn)
  exact colength_drop (pow_ne_zero m h.nz) hs (h.factor ho).le (h.weak_lifts ho hq)

theorem next_bound (h : Chart f x y s t) (ho : HasOrder Q m)
    (hn : Q ≠ ⊤) (hq : maximalIdeal A ≤ Q.radical)
    (hb : Order.coheight Q ≤ (n : ℕ∞) + 1) :
    Order.coheight (weak f Q s m) ≤ (n : ℕ∞) := by
  have hl := (h.drop ho hn hq).trans hb
  exact (ENat.add_le_add_iff_right (by simp : (1 : ℕ∞) ≠ ⊤)).mp hl

/-- The initial form may vanish in the chosen direction. The residual ideal
can still be used as the input of a strictly shorter induction. -/
theorem step [IsNoetherianRing A] (h : Chart f x y s t)
    (hn : Q ≠ ⊤) (hq : maximalIdeal A ≤ Q.radical) :
    ∃ m, 0 < m ∧ HasOrder Q m ∧
      Ideal.map f Q = Ideal.span {s ^ m} * weak f Q s m ∧
      maximalIdeal B ≤ (weak f Q s m).radical ∧
      Module.length B (B ⧸ weak f Q s m) + 1 ≤ Module.length A (A ⧸ Q) ∧
      Module.length A (A ⧸ Q) < ⊤ := by
  obtain ⟨m,ho⟩ := h.order hq
  refine ⟨m,ho.pos hn,ho,h.factor ho,h.isolated ho hq,?_,?_⟩
  · rw [quotient_length,quotient_length]
    exact h.drop ho hn hq
  · rw [quotient_length]
    exact finite_colength hq

end Chart

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.SurfaceDescent
