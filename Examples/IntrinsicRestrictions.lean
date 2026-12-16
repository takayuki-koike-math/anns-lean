import ANNS.ChapterII.OpenDerivedGlobal
import ANNS.ChapterII.OpenRegularSmooth
import ANNS.ChapterII.IntrinsicRepresentative

open CategoryTheory TopologicalSpace ANNS ANNS.ChapterII

noncomputable section

open CategoryTheory.Limits Opposite ANNS.ChapterII.SheafModules
open ANNS.ChapterII.SheafModules.OpenDerived
open ANNS.ChapterII.SheafModules.CompactMV.Intrinsic (onRing onOpen)
open scoped ContDiff Manifold

universe u

variable {X : TopCat.{u}} (R : Sheaf (Opens.grothendieckTopology X) RingCat.{u})
    (F : SheafOfModules.{u} R) (U V : Opens X)

-- RΓ(U, F) identifies with cohomology on U with its restricted ring of scalars.
example (q : ℕ) :
    (sheafCohomology X R U q).obj F ≅
      (scalars R U).obj ((sheafCohomology (TopCat.of U) (onRing R U) ⊤ q).obj
        ((onOpen R U).obj F)) :=
  (modules R U q).app F

example (i : V ≤ U) (q : ℕ) :
    restrictGlobal R U q ≫ restrict R i q = restrictGlobal R V q :=
  restrictGlobal_comp R i q

-- Two opens covering X, with no separation or countability hypotheses.
example (h : U ⊔ V = ⊤) (q : ℕ) :
    ExactPair (moduleSubtract R F U V q) (connecting R F h q) ∧
    ExactPair (connecting R F h q) (moduleDiagonal R F U V (q+1)) :=
  ((proposition_3_67_modules R F h).2 q).2

example {G : SheafOfModules.{u} R} (f : F ⟶ G) (h : U ⊔ V = ⊤) (q : ℕ) :
    connecting R F h q ≫ (sheafCohomology X R ⊤ (q+1)).map f =
      (intrinsic R (U ⊓ V) q).map f ≫ connecting R G h q :=
  connecting_natural R f h q

-- A smooth module in one degree has no positive cohomology on any open,
-- including after restricting the scalars along an arbitrary morphism.
open ANNS.ChapterII.FunctionRegularity
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [ChartedSpace E X] [IsManifold 𝓘(ℝ,E) ∞ X] [T2Space X] [SigmaCompactSpace X]

example (M : SheafOfModules.{u} (smoothFunctions 𝓘(ℝ,E) X).sheaf)
    (α : R ⟶ (smoothFunctions 𝓘(ℝ,E) X).sheaf) (q : ℕ) (hq : 0 < q) :
    IsZero ((sheafCohomology X R U q).obj ((SheafOfModules.restrictScalars α).obj M)) :=
  OpenRestriction.smooth_acyclic U 𝓘(ℝ,E) R M α q hq
