module

public import ANNS.ChapterII.ParallelLinearAdjoint
public import ANNS.ChapterII.ParallelLinearNaturality

/-! # ANNS II.3.47, II.3.65, II.3.73, II.3.80, II.3.83. Stalkwise tests and transport of exactness for abelian sheaves. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite

namespace ANNS.ChapterII.LocalDeRham.LinearPull

open TopCat.Presheaf OrderedCech
universe u
variable {X : TopCat.{u}} {F G : AbSheaf X}

abbrev onStalk (a : F ⟶ G) (x : X) :=
  (stalkFunctor AddCommGrpCat.{u} x).map a.hom

theorem mono_stalk_iff (a : F ⟶ G) :
    Mono a ↔ ∀ x : X, Function.Injective (onStalk a x) := by
  rw [← ShortComplex.exact_iff_mono (S := ShortComplex.mk (0 : F ⟶ F) a (by simp)) (by simp),
    TopCat.Sheaf.exact_iff_stalkFunctor_map_exact]
  refine forall_congr' fun x ↦ ?_
  rw [← AddCommGrpCat.mono_iff_injective]
  exact ShortComplex.exact_iff_mono _ (by simp)

theorem epi_stalk_iff (a : F ⟶ G) :
    Epi a ↔ ∀ x : X, Function.Surjective (onStalk a x) := by
  rw [← ShortComplex.exact_iff_epi (S := ShortComplex.mk a (0 : G ⟶ G) (by simp)) (by simp),
    TopCat.Sheaf.exact_iff_stalkFunctor_map_exact]
  refine forall_congr' fun x ↦ ?_
  rw [← AddCommGrpCat.epi_iff_surjective]
  exact ShortComplex.exact_iff_epi _ (by simp)

theorem abelian_exact {A B C : AddCommGrpCat.{u}} {f : A ⟶ B} {g : B ⟶ C}
    (h : ExactPair f g) : Function.Exact f g :=
  (ShortComplex.ab_exact_iff_function_exact _).mp h.choose_spec

section
variable {R S T R' S' T' : Type*}
    [AddCommMonoid R] [AddCommMonoid S] [AddCommMonoid T]
    [AddCommMonoid R'] [AddCommMonoid S'] [AddCommMonoid T']

theorem transfer_exact (a : R ≃+ R') (b : S ≃+ S') (c : T ≃+ T')
    {f : R → S} {g : S → T} {f' : R' → S'} {g' : S' → T'}
    (p : ∀ x, f' (a x) = b (f x)) (q : ∀ y, g' (b y) = c (g y)) :
    Function.Exact f' g' ↔ Function.Exact f g := by
  have e (y : S) : (g' (b y) = 0 ↔ b y ∈ Set.range f') ↔ (g y = 0 ↔ y ∈ Set.range f) := by
    rw [q,map_eq_zero_iff _ c.injective]
    refine iff_congr Iff.rfl ?_
    constructor
    · rintro ⟨x,hx⟩
      obtain ⟨x,rfl⟩ := a.surjective x
      exact ⟨x,b.injective ((p x).symm.trans hx)⟩
    · rintro ⟨x,rfl⟩
      exact ⟨a x,p x⟩
  exact ⟨fun h y ↦ (e y).mp (h (b y)),fun h y ↦ by
    obtain ⟨z,rfl⟩ := b.surjective y
    exact (e z).mpr (h z)⟩
end

end ANNS.ChapterII.LocalDeRham.LinearPull
