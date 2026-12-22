module

public import ANNS.ChapterIII.SurfaceDescentOrder

/-! # ANNS III.2.71–72. Colength at an isolated point -/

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

variable [IsLocalRing A] [IsNoetherianRing A]

theorem contains_power (h : maximalIdeal A ≤ Q.radical) :
    ∃ n, maximalIdeal A ^ n ≤ Q :=
  Ideal.exists_pow_le_of_le_radical_of_fg h (IsNoetherian.noetherian _)

/-- The unit ideal is included, with colength zero. -/
theorem finite_colength (h : maximalIdeal A ≤ Q.radical) : Order.coheight Q < ⊤ := by
  let f := Ideal.Quotient.mk Q
  have hs : Function.Surjective f := Ideal.Quotient.mk_surjective
  have ht : IsArtinianRing (A ⧸ Q) := by
    refine isArtinianRing_iff_krullDimLE_zero.mpr (Ring.krullDimLE_zero_iff.mpr ?_)
    intro P hp
    have h₁ : Q ≤ Ideal.comap f P := by
      intro z hz
      change f z ∈ P
      rw [show f z = 0 from Ideal.Quotient.eq_zero_iff_mem.mpr hz]
      exact P.zero_mem
    have h₂ : maximalIdeal A ≤ Ideal.comap f P := by
      intro z hz
      obtain ⟨d,hd⟩ := h hz
      exact (Ideal.IsPrime.comap f (K := P)).mem_of_pow_mem d (h₁ hd)
    refine Ideal.isMaximal_iff.mpr ⟨fun he => hp.ne_top (P.eq_top_iff_one.mpr he),?_⟩
    intro K z _ hn hz
    by_contra hk
    have hc : Ideal.comap f K ≠ ⊤ := by
      intro he
      have he₁ : f 1 ∈ K := show (1 : A) ∈ Ideal.comap f K by rw [he]; trivial
      exact hk (by simpa only [map_one] using he₁)
    exact hn (((Ideal.comap_le_comap_iff_of_surjective f hs K P).mp
      ((le_maximalIdeal hc).trans h₂)) hz)
  rw [← quotient_length, Module.length_eq_of_surjective (R := A ⧸ Q)
    (S := A) (M := A ⧸ Q) (show Function.Surjective (algebraMap A (A ⧸ Q)) from hs)]
  exact lt_top_iff_ne_top.mpr Module.length_ne_top

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.SurfaceDescent
