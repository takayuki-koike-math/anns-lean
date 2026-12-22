module

public import ANNS.ChapterIII.SurfaceDescentSlope

/-! # ANNS III.2.71–72. The exact order of a nonzero ideal -/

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

structure HasOrder (Q : Ideal A) (m : ℕ) : Prop where
  bound : Q ≤ maximalIdeal A ^ m
  sharp : ¬ Q ≤ maximalIdeal A ^ (m + 1)

theorem HasOrder.pos (h : HasOrder Q m) (hn : Q ≠ ⊤) : 0 < m := by
  by_contra! he
  apply h.sharp
  rw [Nat.eq_zero_of_le_zero he,zero_add,pow_one]
  exact le_maximalIdeal hn

theorem has_order [IsNoetherianRing A] (hn : Q ≠ ⊥) : ∃ m, HasOrder Q m := by
  have h : ∃ n : ℕ, ¬ Q ≤ maximalIdeal A ^ (n + 1) := by
    by_contra! hb
    apply hn
    apply bot_unique
    rw [← Ideal.iInf_pow_eq_bot_of_isLocalRing (maximalIdeal A)
      (maximalIdeal.isMaximal A).ne_top]
    apply le_iInf
    rintro (_ | n)
    · simp
    · exact hb n
  refine ⟨Nat.find h,?_,Nat.find_spec h⟩
  generalize he : Nat.find h = m
  cases m with
  | zero => simp
  | succ n =>
    exact not_not.mp (Nat.find_min h (show n < Nat.find h by omega))

namespace Chart

theorem nonzero [IsDomain B] (h : Chart f x y s t) (hq : maximalIdeal A ≤ Q.radical) :
    Q ≠ ⊥ := by
  obtain ⟨r,hr⟩ := hq h.x_mem
  intro he
  rw [he,Ideal.mem_bot] at hr
  exact pow_ne_zero r h.nz (by rw [← h.first,← map_pow,hr,map_zero])

theorem order [IsDomain B] [IsNoetherianRing A] (h : Chart f x y s t)
    (hq : maximalIdeal A ≤ Q.radical) : ∃ m, HasOrder Q m :=
  has_order (h.nonzero hq)

end Chart

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.SurfaceDescent
