module

public import ANNS.ChapterIII.WeierstrassProjection
public import ANNS.ChapterIII.FiniteLiftCounts

/-! # ANNS III.2.55. Real roots on a simplex of constant complex fiber size

Conjugation fixes a sheet throughout its open simplex as soon as it fixes
a single value there. This counts distinct real roots without assumptions
on the multiplicities of the complex roots.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1200000

open Set Function ANNS.SimplicialStars ANNS.RootContinuity
open scoped Classical

namespace ANNS.ChapterIII.Triangulations.WeierstrassLift

open CWBridge FiniteLift

variable {Y ι : Type} {n : ℕ} {a : Y → Fin n → ℂ}

/-- Conjugation preserves the root locus of a polynomial with real coefficients. -/
theorem locus_star_of_real (hr : ∀ y i, star (a y i) = a y i) :
    ∀ y z, (y,z) ∈ locus a → (y,star z) ∈ locus a := by
  intro y z hz
  let P := coefficientPolynomial (a y)
  have hm : P.map (starRingEnd ℂ) = P := by
    apply monic_eq_of_lower_coeff
    intro i
    change (P.val.map (starRingEnd ℂ)).coeff i = P.val.coeff i
    rw [Polynomial.coeff_map, show P.val.coeff i = a y i from coefficientPolynomial_coeff _ _]
    exact hr y i
  have he : P.val.map (starRingEnd ℂ) = P.val := congrArg Subtype.val hm
  change P.val.eval z = 0 at hz
  change P.val.eval (starRingEnd ℂ z) = 0
  rw [← he, Polynomial.eval_map_apply, hz, map_zero]

variable [TopologicalSpace Y] {T : Triangulation Y ι}

/-- Transport of fixed points of a continuous map over the base along an open simplex. -/
private theorem fixed_le {X : Type} [TopologicalSpace X] {p : X → Y}
    (h : OverFaces p T) (hf : ∀ y, (p ⁻¹' {y}).Finite)
    {r : X → X} (hr : Continuous r) (hp : ∀ x, p (r x) = p x)
    {A : Set X} (ha : ∀ x, x ∈ A ↔ r x = x)
    {y z : Y} (hyz : Shared T y z) :
    (A ∩ p ⁻¹' {y}).ncard ≤ (A ∩ p ⁻¹' {z}).ncard := by
  obtain ⟨s,hy,hz⟩ := hyz
  have hs := hy.mem (T.homeomorph y).property
  let M (u : Y) := A ∩ p ⁻¹' {u}
  let : Finite ↥(M z) := ((hf z).subset inter_subset_right).to_subtype
  have ex (x : M y) : ∃ g : Y → X, SectionOn p (stratum T s) g ∧ g y = x.val := by
    have e : p x.val = y := x.property.2
    obtain ⟨g,hg,hx⟩ := section_on_stratum h hs
      (show p x.val ∈ stratum T s by rw [e]; exact hy)
    exact ⟨g,hg,(congrArg g e.symm).trans hx⟩
  choose g hg eg using ex
  have fixed (x : M y) : g x z ∈ M z := by
    have hk : SectionOn p (stratum T s) (r ∘ g x) :=
      ⟨hr.comp_continuousOn (hg x).1,fun u hu => (hp _).trans ((hg x).2 _ hu)⟩
    have eq : (r ∘ g x) y = g x y := by
      rw [comp_apply, eg]
      exact (ha _).mp x.property.1
    exact ⟨(ha _).mpr (hk.unique (hg x) (h s hs) (stratum_preconnected hs) hy eq hz),
      (hg x).2 _ hz⟩
  apply Nat.card_le_card_of_injective (fun x : M y => (⟨g x z,fixed x⟩ : M z))
  intro x w e
  have eq := (hg x).unique (hg w) (h s hs) (stratum_preconnected hs) hz
    (show g x z = g w z from congrArg Subtype.val e)
  exact Subtype.ext ((eg x).symm.trans ((eq hy).trans (eg w)))

/-- Constant distinct complex root count implies constant distinct real root
count on the same open simplices, provided the locus is conjugation invariant. -/
theorem real_sheets [T2Space Y] (ha : Continuous a)
    (hr : ∀ y z, (y,z) ∈ locus a → (y,star z) ∈ locus a)
    (hc : ∀ {y z}, Shared T y z → ((proj a) ⁻¹' {y}).ncard = ((proj a) ⁻¹' {z}).ncard) :
    ∀ {y z}, Shared T y z →
      ({x : locus a | star x.val.2 = x.val.2} ∩ (proj a) ⁻¹' {y}).ncard =
      ({x : locus a | star x.val.2 = x.val.2} ∩ (proj a) ⁻¹' {z}).ncard := by
  let r : locus a → locus a := fun x => ⟨(x.val.1,star x.val.2),hr _ _ x.property⟩
  have hR : Continuous r :=
    ((continuous_fst.comp continuous_subtypeVal).prodMk
      (continuous_snd.comp continuous_subtypeVal).star).subtype_mk _
  have he (x : locus a) : x ∈ {w : locus a | star w.val.2 = w.val.2} ↔ r x = x :=
    ⟨fun h => Subtype.ext (Prod.ext rfl h),fun h => congrArg (fun w : locus a => w.val.2) h⟩
  have h := over_faces_of_count (proper ha) (isOpenMap ha) (finite a) hc
  intro y z hyz
  exact le_antisymm (fixed_le h (finite a) hR (fun _ => rfl) he hyz)
    (fixed_le h (finite a) hR (fun _ => rfl) he hyz.symm)

end ANNS.ChapterIII.Triangulations.WeierstrassLift
