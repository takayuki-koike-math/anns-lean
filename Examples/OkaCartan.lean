import Oka.GrauertLocalNormalization
import Oka.DerivedSectionsVanishing

-- The three coherence theorems on domains in complex affine space.
#check Oka.AnalyticSheaf.oka_first
#check Oka.AnalyticSheaf.oka_second
#check Oka.AnalyticSheaf.oka_third

-- On reduced Hausdorff analytic spaces, including normalization.
#check Oka.Grauert.Normalize.oka_three
#check Oka.Grauert.Normalize.of_atlas
#check Oka.Grauert.Normalize.direct_coherent

-- Proper direct images and Cartan A and B.
#check Oka.Grauert.grauert_hausdorff
#check Oka.Stein.IsStein.cartan
#check Oka.Stein.Thickening.cartan
#check Oka.Grauert.DerivedSections.stein

open CategoryTheory Oka.Stein Oka.AnalyticSheaf

variable {X : Type} [TopologicalSpace X] [T2Space X]
  [LocallyCompactSpace X] [SigmaCompactSpace X]
  {A : Functions X} (H : IsStein A)
  {F : SheafOfModules.{0} A.R} (hF : Coherent A.R F)

include H hF

-- A. The canonical morphism from the free module on global sections is epic.
example : Epi (F.freeHomEquiv.symm (id : F.sections → F.sections)) :=
  (H.cartan hF).1

-- B. The underlying sheaf of abelian groups has zero cohomology in positive degrees.
example (q : ℕ) (hq : 0 < q) :
    Subsingleton (((SheafOfModules.toSheaf A.R).obj F).H q) :=
  (H.cartan hF).2 q hq
