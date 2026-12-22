module

public import ANNS.ChapterIII.CupFigure
public import ANNS.ChapterIII.CupNetPacking

/-! # Perturbing a finite net one point at a time

At a new point only the subsets of its already chosen neighbors matter.
For each small subset choose one adapted normal annihilating its lifts,
then use simultaneous avoidance. The witnesses on older subsets persist.
-/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 600000

open Set Function
open scoped Classical

namespace ANNS.ChapterIII.IntersectionCup.NetPacking
open Figure

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {S : Set E} {G : E → E} {p N : ℕ} {ε δ : ℝ}

/-- Finset-indexed version of the linear-algebraic choice of a normal. -/
theorem normal_on_finset (D : E →L[ℝ] E) (hD : ∀ z, D (D z) = D z)
    (hpr : p ≤ Module.finrank ℝ (LinearMap.range D.toLinearMap))
    {Q : Finset E} (hq : Q.card ≤ p+1) (v : E → Ambient E) :
    ∃ L : Ambient E →L[ℝ] ℝ, ‖L‖ = 1 ∧ Adapted D L ∧ ∀ y ∈ Q, L (v y) = 0 := by
  let e : Fin Q.card ≃ Q := (Fintype.equivFinOfCardEq (Fintype.card_coe Q)).symm
  obtain ⟨L,hL,ha,hv⟩ := exists_normal D hD hpr hq (fun j => v (e j))
  refine ⟨L,hL,ha,?_⟩
  intro y hy
  obtain ⟨i,hi⟩ := e.surjective ⟨y,hy⟩
  simpa only [hi] using hv i

/-- One point avoiding the spans of all small subsets of a given set of
neighbors. The empty subset is allowed, as needed for singleton figures. -/
theorem exists_new_point (x : E) (D : E →L[ℝ] E) (hD : ∀ z, D (D z) = D z)
    (hpr : p ≤ Module.finrank ℝ (LinearMap.range D.toLinearMap))
    (hchoice : ∀ (J : Type) [Fintype J], Fintype.card J ≤ 2^N →
      ∀ L : J → Ambient E →L[ℝ] ℝ, (∀ j, ‖L j‖ = 1 ∧ Adapted D (L j)) →
        ∃ z ∈ S, dist x z ≤ ε/4 ∧ ∀ j, δ ≤ |L j (lift (ε⁻¹ • (z - x)))|)
    (U : Finset E) (hu : U.card ≤ N) (f : E → E) :
    ∃ z ∈ S, dist x z ≤ ε/4 ∧
      ∀ Q : Finset E, Q ⊆ U → Q.card ≤ p+1 →
        ∃ L : Ambient E →L[ℝ] ℝ, ‖L‖ = 1 ∧ δ ≤ |L (lift (ε⁻¹ • (z - x)))| ∧
          ∀ y ∈ Q, L (lift (ε⁻¹ • (f y - x))) = 0 := by
  let A := U.powerset.filter fun Q => Q.card ≤ p+1
  have hA : Fintype.card A ≤ 2^N := by
    rw [Fintype.card_coe]
    calc
      A.card ≤ U.powerset.card := Finset.card_filter_le _ _
      _ = 2^U.card := Finset.card_powerset U
      _ ≤ 2^N := Nat.pow_le_pow_right (by decide) hu
  have h (j : A) := normal_on_finset D hD hpr (Q := j.val)
    (Finset.mem_filter.mp j.property).2 (fun y => lift (ε⁻¹ • (f y - x)))
  choose L hL ha he using h
  obtain ⟨z,hz,hd,hs⟩ := hchoice A hA L (fun j => ⟨hL j,ha j⟩)
  refine ⟨z,hz,hd,?_⟩
  intro Q hq hk
  let j : A := ⟨Q,Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hq,hk⟩⟩
  exact ⟨L j,hL j,hs j,he j⟩

/-- Every small figure of diameter at most twelve net scales has a separated
vertex. The center of normalization is its original, unperturbed position. -/
theorem exists_perturbation (P : Finset E) (hsub : (↑P : Set E) ⊆ S)
    (hN : ∀ x : E, (P.filter fun y => dist x y ≤ 12 * ε).card ≤ N)
    (hD : ∀ x ∈ S, ∀ z, fderiv ℝ G x (fderiv ℝ G x z) = fderiv ℝ G x z)
    (hpr : ∀ x ∈ S, p ≤ Module.finrank ℝ (LinearMap.range (fderiv ℝ G x).toLinearMap))
    (hchoice : ∀ x ∈ S, ∀ (J : Type) [Fintype J], Fintype.card J ≤ 2^N →
      ∀ L : J → Ambient E →L[ℝ] ℝ,
        (∀ j, ‖L j‖ = 1 ∧ Adapted (fderiv ℝ G x) (L j)) →
          ∃ y ∈ S, dist x y ≤ ε/4 ∧ ∀ j, δ ≤ |L j (lift (ε⁻¹ • (y - x)))|) :
    ∃ f : E → E, (∀ x ∈ P, f x ∈ S ∧ dist x (f x) ≤ ε/4) ∧
      ∀ Q : Finset E, Q ⊆ P → Q.Nonempty → Q.card ≤ p+2 →
        (∀ x ∈ Q, ∀ y ∈ Q, dist x y ≤ 12 * ε) →
          ∃ x ∈ Q, ∃ L : Ambient E →L[ℝ] ℝ, ‖L‖ = 1 ∧
            δ ≤ |L (lift (ε⁻¹ • (f x - x)))| ∧
            ∀ y ∈ Q, y ≠ x → L (lift (ε⁻¹ • (f y - x))) = 0 := by
  induction P using Finset.induction_on with
  | empty =>
    refine ⟨id,by simp,?_⟩
    rintro Q hq ⟨x,hx⟩
    exact (Finset.notMem_empty x (hq hx)).elim
  | @insert x P hx ih =>
    have hxs : x ∈ S := hsub (Finset.mem_insert_self x P)
    have hP : (↑P : Set E) ⊆ S := fun y hy => hsub (Finset.mem_insert_of_mem hy)
    have hN' (a : E) : (P.filter fun y => dist a y ≤ 12 * ε).card ≤ N := by
      refine (Finset.card_le_card ?_).trans (hN a)
      intro y hy
      obtain ⟨h,h'⟩ := Finset.mem_filter.mp hy
      exact Finset.mem_filter.mpr ⟨Finset.mem_insert_of_mem h,h'⟩
    obtain ⟨f,hf,hq⟩ := ih hP hN'
    obtain ⟨z,hz,hd,hs⟩ := exists_new_point x (fderiv ℝ G x) (hD x hxs)
      (hpr x hxs) (hchoice x hxs) _ (hN' x) f
    let g := update f x z
    have he : g x = z := update_self x z f
    have hold (y : E) (hy : y ∈ P) : g y = f y :=
      update_of_ne (show y ≠ x from fun e => hx (e ▸ hy)) _ _
    refine ⟨g,?_,?_⟩
    · intro y hy
      rcases Finset.mem_insert.mp hy with ey | h
      · rw [ey,he]
        exact ⟨hz,hd⟩
      · rw [hold y h]
        exact hf y h
    intro Q hQ hne hk hdiam
    by_cases h : x ∈ Q
    · have hu : Q.erase x ⊆ P.filter (fun y => dist x y ≤ 12 * ε) := by
        intro y hy
        obtain ⟨hyx,hy'⟩ := Finset.mem_erase.mp hy
        exact Finset.mem_filter.mpr
          ⟨(Finset.mem_insert.mp (hQ hy')).resolve_left hyx,hdiam x h y hy'⟩
      have hk' : (Q.erase x).card ≤ p+1 := by rw [Finset.card_erase_of_mem h]; omega
      obtain ⟨L,hL,hδ,hvan⟩ := hs _ hu hk'
      refine ⟨x,h,L,hL,by rw [he]; exact hδ,?_⟩
      intro y hy hyx
      rw [hold y ((Finset.mem_insert.mp (hQ hy)).resolve_left hyx)]
      exact hvan y (Finset.mem_erase.mpr ⟨hyx,hy⟩)
    · have sub : Q ⊆ P := by
        intro y hy
        exact (Finset.mem_insert.mp (hQ hy)).resolve_left (fun e => h (e ▸ hy))
      obtain ⟨a,ha,L,hL,hδ,hvan⟩ := hq Q sub hne hk hdiam
      refine ⟨a,ha,L,hL,by rw [hold a (sub ha)]; exact hδ,?_⟩
      intro y hy hya
      rw [hold y (sub hy)]
      exact hvan y hy hya

end ANNS.ChapterIII.IntersectionCup.NetPacking
