import ANNS.ChapterII.IntrinsicModuleSequence

open CategoryTheory TopologicalSpace ANNS ANNS.ChapterII

noncomputable section

open CategoryTheory.Limits Opposite ANNS.ChapterII.SheafModules
open ANNS.ChapterII.SheafModules.CompactMV.Intrinsic

universe u

variable {X : TopCat.{u}} (R : Sheaf (Opens.grothendieckTopology X) RingCat.{u})
    [T2Space X] (F : SheafOfModules.{u} R) (U V : Opens X)

-- Compute the cohomology of the actual restriction F|U, with scalars
-- restricted along Γ(X,R) → Γ(U,R). No paracompactness is required.
example (q : ℕ) :
    (cohomologyWithSupports R (CompactMV.withinOpen U) q).obj F ≅
      (restrictScalars R U).obj
        ((compactCohomology (X := TopCat.of U) (onRing R U) q).obj ((onOpen R U).obj F)) :=
  (modules R U q).app F

-- Extension by zero preserves the set of germs that are nonzero.
example (s : (localFunctor R U).obj F) :
    supp R ((extendSectionsTop R U).app F s).val =
      (inc U) '' (supp (X := TopCat.of U) (onRing R U)
        (F := (onOpen R U).obj F) s.val) :=
  extensionTop_image R U F s

-- Cohomological extension in degree zero really is the section-level operation.
example :
    (extensionTop R U 0).app F ≫ (support_zero R (Supports.compact X)).hom.app F =
      (localZero R U).hom.app F ≫ (extendSectionsTop R U).app F :=
  extensionTop_zero R U F

variable [LocallyCompactSpace X]

-- The two restrictions need not be injective sheaves.
example (h : U ⊔ V = ⊤) (q : ℕ) :
    ExactPair (moduleSubtract R F U V q) (moduleConnecting R F h q) ∧
    ExactPair (moduleConnecting R F h q) (moduleDiagonal R F U V (q+1)) :=
  ((proposition_3_74_modules R F h).2 q).2

example (h : U ⊔ V = ⊤) (q : ℕ) :
    connecting R F h q = (MayerVietoris.underlying R ⊤).map (moduleConnecting R F h q) :=
  connecting_linear R F h q
