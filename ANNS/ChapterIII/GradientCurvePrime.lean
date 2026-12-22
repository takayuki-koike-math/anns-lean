module

public import ANNS.ChapterIII.ParameterNumber
public import Mathlib.RingTheory.Ideal.KrullsHeightTheorem

/-! # ANNS III.2.57. Cutting a local analytic germ to dimension at most one while preserving a nonzero function. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2270000
set_option synthInstance.maxHeartbeats 220000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
namespace ANNS.ChapterIII.GradientGraph

set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 5200
open Set Function Filter Topology IsLocalRing
open scoped Classical ENat
variable {A : Type} [CommRing A] [IsNoetherianRing A] [IsLocalRing A]
    {x : A} {I P : Ideal A}

/-- A nonzero nonunit common to all nonzero prime ideals forces a
Noetherian local domain to have dimension at most one. -/
theorem low_dimension [IsDomain A] (hx : x ≠ 0) (hm : x ∈ maximalIdeal A)
    (hp : ∀ P : Ideal A, P.IsPrime → P ≠ ⊥ → x ∈ P) : ringKrullDim A ≤ 1 := by
  let J := Ideal.span ({x} : Set A)
  have hs : J ≤ maximalIdeal A := Ideal.span_le.mpr (singleton_subset_iff.mpr hm)
  have hfin := Ideal.finite_minimalPrimes_of_isNoetherianRing A J
  have hu : (maximalIdeal A : Set A) ⊆ ⋃ P ∈ J.minimalPrimes, (P : Set A) := by
    intro y hy
    by_cases he : y = 0
    · obtain ⟨P,hP,-⟩ := Ideal.exists_minimalPrimes_le hs
      exact mem_iUnion₂.mpr ⟨P,hP,he.symm ▸ P.zero_mem⟩
    obtain ⟨P,hP,-⟩ := Ideal.exists_minimalPrimes_le
      (Ideal.span_le.mpr (singleton_subset_iff.mpr (show y ∈ maximalIdeal A from hy)))
    have hy' : y ∈ P := hP.1.2 (Ideal.mem_span_singleton_self y)
    have h0 : P ≠ ⊥ := fun e => he ((Ideal.mem_bot).mp (e ▸ hy'))
    have ht := hp P hP.isPrime h0
    have hp' : P.height ≤ 1 :=
      Ideal.height_le_one_of_isPrincipal_of_mem_minimalPrimes _ _ hP
    have hl : 1 ≤ J.height :=
      Ideal.one_le_height_span_singleton_of_mem_nonZeroDivisors (mem_nonZeroDivisors_of_ne_zero hx)
    have := hP.isPrime
    have hc : P ∈ J.minimalPrimes :=
      Ideal.mem_minimalPrimes_of_height_le (Ideal.span_le.mpr (singleton_subset_iff.mpr ht)) (hp'.trans hl)
    exact mem_iUnion₂.mpr ⟨P,hc,hy'⟩
  obtain ⟨P,hP,h⟩ := (Ideal.subset_union_prime_finite hfin (f := id) ⊥ ⊥
    (fun _ h _ _ => h.isPrime)).mp hu
  rw [← maximalIdeal_height_eq_ringKrullDim]
  exact WithBot.coe_le_coe.mpr ((Ideal.height_mono h).trans
    (Ideal.height_le_one_of_isPrincipal_of_mem_minimalPrimes J P hP))

omit [IsLocalRing A] in
theorem avoiding_prime (hx : x ∉ I.radical) :
    ∃ P : Ideal A, I ≤ P ∧ P.IsPrime ∧ x ∉ P ∧
      ∀ Q : Ideal A, Q.IsPrime → P < Q → x ∈ Q := by
  let t := {P : Ideal A | I ≤ P ∧ P.IsPrime ∧ x ∉ P}
  have hn : t.Nonempty := by
    rw [Ideal.radical_eq_sInf,Ideal.mem_sInf] at hx
    by_contra he
    exact hx (fun P h => by_contra fun e => he ⟨P,h.1,h.2,e⟩)
  have hw : WellFoundedGT (Ideal A) := IsNoetherian.wf (inferInstance : IsNoetherian A A)
  obtain ⟨P,hP,hh⟩ := wellFounded_gt.has_min t hn
  exact ⟨P,hP.1,hP.2.1,hP.2.2,fun Q hq h => by_contra fun e =>
    hh Q ⟨hP.1.trans h.le,hq,e⟩ h⟩

/-- A prime curve cut through the closed point. -/
theorem curve_prime (hx : x ∉ I.radical) (hm : x ∈ maximalIdeal A) :
    ∃ P : Ideal A, I ≤ P ∧ P.IsPrime ∧ x ∉ P ∧ ringKrullDim (A ⧸ P) ≤ 1 := by
  obtain ⟨P,hI,hP,hn,hh⟩ := avoiding_prime hx
  refine ⟨P,hI,hP,hn,?_⟩
  let q := Ideal.Quotient.mk P
  have hs : Surjective q := Ideal.Quotient.mk_surjective
  have : IsLocalRing (A ⧸ P) := IsLocalRing.of_surjective' q hs
  have hq : q x ≠ 0 := mt Ideal.Quotient.eq_zero_iff_mem.mp hn
  have hg : q x ∈ maximalIdeal (A ⧸ P) := by
    rw [← map_maximalIdeal_of_surjective q hs]
    exact Ideal.mem_map_of_mem q hm
  apply low_dimension hq hg
  intro Q hQ hne
  have hk : Ideal.comap q ⊥ = P := Ideal.mk_ker
  have hl : P < Ideal.comap q Q := by
    apply hk.symm.trans_lt
    exact lt_of_le_of_ne (Ideal.comap_mono bot_le)
      (fun e => hne ((Ideal.comap_injective_of_surjective q hs) e.symm))
  exact hh _ (Ideal.comap_isPrime q Q) hl

end ANNS.ChapterIII.GradientGraph


