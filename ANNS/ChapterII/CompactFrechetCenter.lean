module

public import ANNS.ChapterII.CompactFrechetStrict
public import ANNS.ChapterII.CompactTraceCocycle
public import ANNS.ChapterII.CechGlobalComparison

/-! # II.3.118. The canonical map from the countable direct limit to the center

The target has its given abelian-group structure. The map uses the actual
restriction of ordered cochains and the comparison map to sheaf cohomology.
-/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1100000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite

namespace ANNS.ChapterII.OrderedCech.Comparison.FrechetCech

universe u

variable {X : TopCat.{u}} {ι κ : Type u} {n : ℕ}
open ANNS.NonnegativeCohomology


namespace Sequence

variable {Z : Set X} {F : AbSheaf X} [SectionSpaces F]
    (P : ℕ → Along.Stage Z F) (h : ∀ m, Along.Smaller (P (m+1)) (P m)) (n : ℕ)

def centerLeg (i : ℕ) : term P n i →+ Hs (Trace.inv Z F) n :=
  (kappa _ n ((Trace.tr_cover_iff Z (P i).family).mpr (P i).covers)).comp
    ((Trace.onCoh Z F (P i).family n).hom.toAddMonoidHom.comp
      (cechEquiv F (P i).family n).toAddMonoidHom)

theorem center_transition (i j : ℕ) (hij : i ≤ j) (x : term P n i) :
    centerLeg P n j (transition P h n i j hij x) = centerLeg P n i x := by
  let r := (exists_refinement P h i j hij).some
  change kappa _ n ((Trace.tr_cover_iff Z (P j).family).mpr (P j).covers)
    (Trace.onCoh Z F _ n (cechEquiv F (P j).family n (pullQ F r n x))) = _
  rw [cechEquiv_pull,Trace.onCoh_pull]
  exact kappa_refine (Trace.refine Z r) ((Trace.tr_cover_iff Z (P i).family).mpr (P i).covers) _ _

theorem center_wellDefined (i j : ℕ) (x : term P n i) (y : term P n j)
    (e : leg P h n i x = leg P h n j y) : centerLeg P n i x = centerLeg P n j y := by
  let k := max i j
  have hi : i ≤ k := le_max_left _ _
  have hj : j ≤ k := le_max_right _ _
  let a := transition P h n i k hi x
  let b := transition P h n j k hj y
  have he : leg P h n k a = leg P h n k b :=
    (leg_transition P h n i k hi x).trans (e.trans (leg_transition P h n j k hj y).symm)
  obtain ⟨l,hkl,hl⟩ := Module.DirectLimit.exists_eq_of_of_eq
    (G := term P n) (f := transition P h n) (i := k) (x := a) (y := b) he
  rw [← center_transition P h n i k hi,← center_transition P h n j k hj]
  change centerLeg P n k a = centerLeg P n k b
  rw [← center_transition P h n k l hkl,← center_transition P h n k l hkl b,hl]

def centerValue (x : Limit P h n) : Hs (Trace.inv Z F) n :=
  centerLeg P n (exists_rep P h n x).choose (exists_rep P h n x).choose_spec.choose

theorem centerValue_leg (i : ℕ) (x : term P n i) :
    centerValue P h n (leg P h n i x) = centerLeg P n i x :=
  center_wellDefined P h n _ _ _ _ (exists_rep P h n _).choose_spec.choose_spec

def toCenter : Limit P h n →+ Hs (Trace.inv Z F) n :=
  AddMonoidHom.mk' (centerValue P h n) (by
    intro x y
    obtain ⟨i,a,b,rfl,rfl⟩ := show ∃ i a b, leg P h n i a = x ∧ leg P h n i b = y from
      Module.DirectLimit.exists_of₂ (G := term P n) (f := transition P h n) x y
    rw [← map_add,centerValue_leg,centerValue_leg,centerValue_leg,map_add])

theorem toCenter_leg (i : ℕ) (x : term P n i) :
    toCenter P h n (leg P h n i x) = centerLeg P n i x := centerValue_leg P h n i x

theorem comparison_iff : Function.Bijective (toCenter P h n) ↔
    (∀ i x, centerLeg P n i x = 0 → ∃ j hij, transition P h n i j hij x = 0) ∧
    (∀ z, ∃ i x, centerLeg P n i x = z) := by
  constructor
  · rintro ⟨hi,hs⟩
    constructor
    · intro i x hx
      exact (eventually_zero P h n i x).mp
        (hi ((toCenter_leg P h n i x).trans (hx.trans (map_zero _).symm)))
    · intro z
      obtain ⟨x,rfl⟩ := hs z
      obtain ⟨i,a,rfl⟩ := exists_rep P h n x
      exact ⟨i,a,(toCenter_leg P h n i a).symm⟩
  · rintro ⟨hi,hs⟩
    constructor
    · apply (injective_iff_map_eq_zero _).mpr
      intro x hx
      obtain ⟨i,a,rfl⟩ := exists_rep P h n x
      exact (eventually_zero P h n i a).mpr (hi i a ((toCenter_leg P h n i a).symm.trans hx))
    · intro z
      obtain ⟨i,a,rfl⟩ := hs z
      exact ⟨_,toCenter_leg P h n i a⟩

end Sequence

end ANNS.ChapterII.OrderedCech.Comparison.FrechetCech
