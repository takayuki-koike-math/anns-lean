import ANNS.ChapterII.FineConnectingFormula
import ANNS.ChapterII.SmoothTermComparison

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open ANNS.ChapterII ANNS.ChapterII.SheafModules ANNS.ChapterII.MayerVietoris
universe u

variable {X : TopCat.{u}} (R : Sheaf (Opens.grothendieckTopology X) RingCat.{u})
    (F G : SheafOfModules.{u} R) (f : F ⟶ G) (U V : Opens X)
    (h : U ⊔ V = ⊤)

include h in
example : Mono (left R F U V 0) := (proposition_3_67 R F h).1

example (q : ℕ) : ExactPair (right R F U V q) (boundary R F h q) :=
  ((proposition_3_67 R F h).2 q).2.1

example (q : ℕ) :
    boundary R F h q ≫ (groups R ⊤ (q+1)).map f =
    (groups R (U ⊓ V) q).map f ≫ boundary R G h q :=
  proposition_3_67_natural R f h q

example (K : CochainComplex (SheafOfModules.{u} R) ℕ)
    (hf : ∀ i, IsFine R (K.X i)) : (mv R K U V).ShortExact :=
  fine_shortExact R K h hf

open ANNS.ChapterII.FunctionRegularity
variable [T2Space X] [ParacompactSpace X]
example (M : SheafOfModules.{u} (continuousFunctions X).sheaf) (n : ℕ) :
    IsZero ((sheafCohomology X _ ⊤ (n+1)).obj M) :=
  (example_3_64_continuous X M).2.2 _ (Nat.succ_pos _)
