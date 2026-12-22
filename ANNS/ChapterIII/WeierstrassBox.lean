module

public import ANNS.ChapterIII.WeierstrassProjection

/-! # A small product neighborhood containing all roots over its base

The universal monic family has a closed projection. Thus an open set
containing a full fiber contains all nearby fibers. Only continuity at
the center is needed for the map to coefficient space.
-/

@[expose] public section
noncomputable section

open ANNS.RootContinuity Polynomial Set Filter Topology

namespace ANNS.ChapterIII.Triangulations.WeierstrassLift

variable {n : ℕ}

theorem central_monic (n : ℕ) :
    (coefficientPolynomial (0 : Fin n → ℂ)).val = X ^ n := by
  refine congrArg Subtype.val (monic_eq_of_lower_coeff _
    (Polynomial.MonicDegreeEq.mk _ (monic_X_pow n) (natDegree_X_pow n)) ?_)
  intro i
  rw [coefficientPolynomial_coeff]
  change (0 : ℂ) = (X ^ n : ℂ[X]).coeff i.val
  rw [coeff_X_pow,ite_eq_right (ne_of_lt i.isLt)]

theorem roots_near {Y : Type} [TopologicalSpace Y] {p : Y} {a : Y → Fin n → ℂ}
    (ha : ContinuousAt a p) {W : Set ℂ} (hW : IsOpen W)
    (h : ∀ z, (coefficientPolynomial (a p)).val.eval z = 0 → z ∈ W) :
    ∀ᶠ y in 𝓝 p, ∀ z, (coefficientPolynomial (a y)).val.eval z = 0 → z ∈ W := by
  let e : (Fin n → ℂ) → Fin n → ℂ := id
  let D := proj e '' ((fun x : locus e => x.val.2) ⁻¹' Wᶜ)
  have hd : IsClosed D := (proper (a := e) continuous_id).isClosedMap _
    (hW.isClosed_compl.preimage (continuous_snd.comp continuous_subtypeVal))
  have hp : a p ∈ Dᶜ := by
    rintro ⟨x,hx,he⟩
    apply hx
    apply h
    rw [← he]
    exact x.property
  filter_upwards [ha.preimage_mem_nhds (hd.isOpen_compl.mem_nhds hp)] with y hy
  intro z hz
  by_contra hn
  exact hy ⟨⟨(a y,z),hz⟩,hn,rfl⟩

variable {V : Type} [NormedAddCommGroup V] {a : V → Fin n → ℂ}

theorem small_box (ha : ContinuousAt a 0) (h0 : a 0 = 0)
    {S : Set (V × ℂ)} (hs : S ∈ 𝓝 0) :
    ∃ U : Set V, ∃ W : Set ℂ, IsOpen U ∧ 0 ∈ U ∧ IsOpen W ∧ 0 ∈ W ∧ U ×ˢ W ⊆ S ∧
      ∀ y ∈ U, ∀ z, (coefficientPolynomial (a y)).val.eval z = 0 → z ∈ W := by
  change S ∈ 𝓝 ((0 : V),(0 : ℂ)) at hs
  obtain ⟨A,W,ho,hA,hW,hw,hsub⟩ := mem_nhds_prod_iff'.mp hs
  have hc : ∀ z, (coefficientPolynomial (a 0)).val.eval z = 0 → z ∈ W := by
    intro z hz
    rw [h0,central_monic,eval_pow,eval_X] at hz
    rw [eq_zero_of_pow_eq_zero hz]
    exact hw
  obtain ⟨U,hU,hu,hp⟩ := mem_nhds_iff.mp (inter_mem (ho.mem_nhds hA) (roots_near ha hW hc))
  exact ⟨U,W,hu,hp,hW,hw,fun _ h => hsub ⟨(hU h.1).1,h.2⟩,fun _ hy => (hU hy).2⟩

end ANNS.ChapterIII.Triangulations.WeierstrassLift
