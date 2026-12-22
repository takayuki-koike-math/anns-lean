module

public import ANNS.ChapterIII.SurfaceSequenceInduction

/-! # ANNS III.2.71–72. Prime ideals strictly between zero and the maximal ideal on a factorial surface -/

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
variable {π : T ⟶ R} {ρ : S ⟶ T} {y : T.space}

/-- There is room for at most one intermediate nonzero prime. -/
theorem middle_prime [IsDomain A] (hd : ringKrullDim A ≤ 2)
    {P D : Ideal A} (hp : P.IsPrime) (hd' : D.IsPrime)
    (h₀ : D ≠ ⊥) (hl : D ≤ P) (hm : ¬ maximalIdeal A ≤ P) : P = D := by
  by_contra ne
  let a : PrimeSpectrum A := ⟨⊥,inferInstance⟩
  let b : PrimeSpectrum A := ⟨D,hd'⟩
  let c : PrimeSpectrum A := ⟨P,hp⟩
  let d : PrimeSpectrum A := ⟨maximalIdeal A,inferInstance⟩
  have hab := (PrimeSpectrum.asIdeal_lt_asIdeal a b).mp (bot_lt_iff_ne_bot.mpr h₀)
  have hbc := (PrimeSpectrum.asIdeal_lt_asIdeal b c).mp (lt_of_le_of_ne hl (Ne.symm ne))
  have hcd := (PrimeSpectrum.asIdeal_lt_asIdeal c d).mp
    (lt_of_le_not_ge (le_maximalIdeal hp.ne_top) hm)
  have h₁ : 1 ≤ Order.height b :=
    le_trans (le_add_self) (Order.height_add_one_le hab)
  have h₂ := (add_le_add_left h₁ 1).trans (Order.height_add_one_le hbc)
  have h₃ := (add_le_add_left h₂ 1).trans (Order.height_add_one_le hcd)
  have hu : Order.height d ≤ 2 := WithBot.coe_le_coe.mp
    ((Order.height_le_krullDim d).trans hd)
  have hn := h₃.trans hu
  norm_num at hn

omit [IsLocalRing A] in
theorem prime_member [IsDomain A] [UniqueFactorizationMonoid A]
    {P : Ideal A} (hp : P.IsPrime) (hn : P ≠ ⊥) :
    ∃ a ∈ P, Prime a := by
  obtain ⟨z,hz,h₀⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hn
  suffices ∀ w : A, w ≠ 0 → w ∈ P → ∃ a ∈ P, Prime a from this z h₀ hz
  intro w
  induction w using WfDvdMonoid.induction_on_irreducible with
  | zero => exact fun h _ => False.elim (h rfl)
  | unit a ha => exact fun _ he => False.elim (hp.ne_top (P.eq_top_of_isUnit_mem he ha))
  | mul a p ha hi ih =>
    intro _ he
    rcases hp.mem_or_mem he with h|h
    · exact ⟨p,h,hi.prime⟩
    · exact ih ha h

theorem has_prime_factor [IsDomain A] [UniqueFactorizationMonoid A]
    (hd : ringKrullDim A ≤ 2) (hq : Q ≠ ⊥) (hm : ¬ maximalIdeal A ≤ Q.radical) :
    ∃ p : A, Prime p ∧ Q ≤ Ideal.span {p} := by
  rw [Ideal.radical_eq_sInf] at hm
  obtain ⟨P,⟨h,hp⟩,he⟩ := not_forall.mp (mt le_sInf hm) |>.imp fun _ => not_imp.mp
  obtain ⟨p,hp',h₀⟩ := prime_member hp (ne_bot_of_le_ne_bot hq h)
  have e := middle_prime hd hp ((Ideal.span_singleton_prime h₀.ne_zero).mpr h₀)
    (mt Ideal.span_singleton_eq_bot.mp h₀.ne_zero) ((Ideal.span_singleton_le_iff_mem _).mpr hp') he
  exact ⟨p,h₀,h.trans e.le⟩

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.SurfaceDescent
