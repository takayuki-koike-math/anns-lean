import ANNS.ChapterII.AcyclicNaturality
import ANNS.ChapterII.SheafCohomology

noncomputable section

open CategoryTheory CategoryTheory.Limits ANNS.ChapterII
variable {C D : Type*} [Category C] [Category D] [Abelian C] [Abelian D]
  [EnoughInjectives C] (F : C ⥤ D) [F.Additive] [PreservesFiniteLimits F]

example {S : ShortComplex C} (h : S.ShortExact) :
    ExactPair (F.map S.g) (connectingZero F h) :=
  (proposition_3_47_iii_zero F h).2.2.1

example {S T : ShortComplex C} (h : S.ShortExact) (k : T.ShortExact)
    (f : S ⟶ T) (q : ℕ) :
    derivedBoundary F h q ≫ (F.rightDerived (q+1)).map f.τ₁ =
      (F.rightDerived q).map f.τ₃ ≫ derivedBoundary F k q :=
  proposition_3_47_iii_naturality F h k f q

example {S : ShortComplex C} (h : S.ShortExact) [Injective S.X₂] (n : ℕ) :
    (F.rightDerived (n+1)).obj S.X₃ ≅ (F.rightDerived (n+1+1)).obj S.X₁ :=
  dimensionShift F h (definition_3_48_injective F _) _ (Nat.succ_pos _)

example {A : C} {K : CochainComplex C ℕ} (a : A ⟶ K.X 0)
    (h : IsAcyclicResolution F K a) (q : ℕ) :
    (F.rightDerived q).obj A ≅ ((F.mapHomologicalComplex _).obj K).homology q :=
  proposition_3_49 F h q

open TopologicalSpace Opposite
universe u
attribute [local instance] ANNS.ChapterII.sections_additive
example (X : TopCat.{u}) (R : Sheaf (Opens.grothendieckTopology X) RingCat.{u})
    (U : Opens X) {A : SheafOfModules.{u} R} {K : CochainComplex (SheafOfModules.{u} R) ℕ}
    (a : A ⟶ K.X 0) (h : IsAcyclicResolution (SheafOfModules.evaluation.{u} R (op U)) K a)
    (q : ℕ) : (sheafCohomology X R U q).obj A ≅
      (((SheafOfModules.evaluation.{u} R (op U)).mapHomologicalComplex _).obj K).homology q :=
  proposition_3_49 _ h q
