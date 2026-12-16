module

public import ANNS.ChapterII.ExactnessCriteria
public import Mathlib.Algebra.Category.ModuleCat.AB
public import Mathlib.CategoryTheory.Functor.ReflectsIso.Exact
public import Mathlib.CategoryTheory.Abelian.FunctorCategory

/-! # ANNS II.3.42–43. Exact sequences of diagrams and filtered colimits -/

@[expose] public section
noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace ANNS.ChapterII

universe u v w

variable {I : Type u} [SmallCategory I] {C : Type v} [Category.{w} C] [Abelian C]

theorem pointwise_shortExact (S : ShortComplex (I ⥤ C)) :
    S.ShortExact ↔ ∀ i : I, (S.map ((evaluation I C).obj i)).ShortExact := by
  have h : JointlyReflectIsomorphisms (D := fun _ : I ↦ C)
      (fun i ↦ (evaluation I C).obj i) := by
    constructor
    intro X Y f hf
    exact (NatTrans.isIso_iff_isIso_app f).mpr hf
  exact h.shortExact_iff S

/-- No filteredness is needed for these two one-sided assertions. -/
theorem corollary_3_42 {R : Type u} [Ring R] (S : ShortComplex (I ⥤ ModuleCat.{u} R))
    (h : ∀ i : I, (S.map ((evaluation I _).obj i)).ShortExact) :
    ((S.map colim).Exact ∧ Epi (colim.map S.g)) ∧ ((S.map lim).Exact ∧ Mono (lim.map S.f)) := by
  have hs := (pointwise_shortExact S).mpr h
  have := remark_3_39_left (lim : (I ⥤ ModuleCat.{u} R) ⥤ _)
  have := remark_3_39_right (colim : (I ⥤ ModuleCat.{u} R) ⥤ _)
  exact ⟨(CategoryTheory.Functor.preservesFiniteColimits_iff_forall_exact_map_and_epi
    colim).mp inferInstance S hs, (CategoryTheory.Functor.preservesFiniteLimits_iff_forall_exact_map_and_mono
    lim).mp inferInstance S hs⟩

/-- Stacks Tags 00DB and 0032. Mathlib supplies AB5 for an arbitrary small filtered shape. -/
theorem proposition_3_43 [IsFiltered I] {R : Type u} [Ring R]
    (S : ShortComplex (I ⥤ ModuleCat.{u} R))
    (h : ∀ i : I, (S.map ((evaluation I _).obj i)).ShortExact) :
    (S.map colim).ShortExact :=
  ((pointwise_shortExact S).mpr h).map_of_exact colim

end ANNS.ChapterII
