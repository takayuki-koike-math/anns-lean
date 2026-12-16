module

public import ANNS.ChapterII.LocallyConstantScalars
public import ANNS.ChapterII.AcyclicNaturality

/-! # ANNS II.3.65–66. Local exactness and separate module structures on individual terms -/

@[expose] public section
noncomputable section

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite

namespace ANNS.ChapterII

universe u

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace SheafModules

variable {X : TopCat.{u}} (R : Sheaf (Opens.grothendieckTopology X) RingCat.{u})

variable {S : Sheaf (Opens.grothendieckTopology X) RingCat.{u}}
    {A : SheafOfModules.{u} R} {K : CochainComplex (SheafOfModules.{u} R) ℕ}

/-- The resolution maps are only R-linear. There is no condition of
S-linearity on a differential. The last field is a local primitive criterion. -/
structure LocalResolution (α : R ⟶ S) (K : CochainComplex (SheafOfModules.{u} R) ℕ)
    (a : A ⟶ K.X 0) : Prop where
  terms : ∀ n, ∃ M : SheafOfModules.{u} S,
    Nonempty ((SheafOfModules.restrictScalars α).obj M ≅ K.X n)
  mono : ∀ x, Function.Injective (stalkMap R x a).hom
  augmentation : a ≫ K.d 0 1 = 0
  first : ∀ x (z : stalkObj R x (K.X 0)), (stalkMap R x (K.d 0 1)).hom z = 0 →
    ∃ t, (stalkMap R x a).hom t = z
  primitive : ∀ n x (z : stalkObj R x (K.X (n+1))),
    (stalkMap R x (K.d (n+1) (n+2))).hom z = 0 →
      ∃ t, (stalkMap R x (K.d n (n+1))).hom t = z

variable {a : A ⟶ K.X 0} {α : R ⟶ S}

theorem local_resolution_first (h : LocalResolution R α K a) : ExactPair a (K.d 0 1) := by
  refine ⟨h.augmentation,(exact_iff_stalkFunctor_map_exact _).mpr ?_⟩
  intro x
  exact (ShortComplex.moduleCat_exact_iff _).mpr (h.first x)

theorem local_resolution_exact (h : LocalResolution R α K a) (n : ℕ) : K.ExactAt (n+1) := by
  rw [K.exactAt_iff' n (n+1) (n+2) (by simp) (by simp)]
  apply (exact_iff_stalkFunctor_map_exact _).mpr
  intro x
  exact (ShortComplex.moduleCat_exact_iff _).mpr (h.primitive n x)

attribute [local instance] ANNS.ChapterII.sections_additive

variable [T2Space X] [ParacompactSpace X]

theorem local_resolution_acyclic (h : LocalResolution R α K a)
    (hs : IsSoft S (Regular S)) :
    IsAcyclicResolution (SheafOfModules.evaluation R (op ⊤)) K a := by
  refine ⟨(mono_iff_injective_stalkMap a).mpr h.mono,local_resolution_first R h,
    local_resolution_exact R h,?_⟩
  intro n
  obtain ⟨M,⟨e⟩⟩ := h.terms n
  exact soft_acyclic R (soft_of_iso R e (soft_restrict R α M (soft_of_soft_ring S M hs)))

def example_3_65_comparison (h : LocalResolution R α K a)
    (hs : IsSoft S (Regular S)) (q : ℕ) :
    (sheafCohomology X R ⊤ q).obj A ≅
      (((SheafOfModules.evaluation R (op ⊤)).mapHomologicalComplex _).obj K).homology q :=
  proposition_3_49 _ (local_resolution_acyclic R h hs) q

def example_3_65_two_resolutions {L : CochainComplex (SheafOfModules.{u} R) ℕ}
    {b : A ⟶ L.X 0} (h : LocalResolution R α K a) (k : LocalResolution R α L b)
    (hs : IsSoft S (Regular S)) (q : ℕ) :
    (((SheafOfModules.evaluation R (op ⊤)).mapHomologicalComplex _).obj K).homology q ≅
      (((SheafOfModules.evaluation R (op ⊤)).mapHomologicalComplex _).obj L).homology q :=
  (example_3_65_comparison R h hs q).symm ≪≫ example_3_65_comparison R k hs q

end SheafModules

end ANNS.ChapterII
