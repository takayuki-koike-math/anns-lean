import ANNS.ChapterII.HomExtLeray
import ANNS.ChapterII.HomExtCriterion

open CategoryTheory TopologicalSpace ANNS ANNS.ChapterII

noncomputable section

open AlgebraicGeometry Ringed Ringed.Modules Ringed.InternalHom
open SplittingClass SheafModules.Obstruction
universe u
variable {X : RingedSpace.{u}} {M N : Modules.Mod X}
    {C : ShortComplex (Modules.Mod X)} (h : C.ShortExact)
    (hm : FiniteLocallyFree M) (hq : FiniteLocallyFree C.X₃)
open OrderedCech OrderedCech.Comparison CategoryTheory.Abelian YonedaExtension

-- Take Ext in the category of sheaves of modules. The output is the
-- derived global section functor with its module of coefficients.
include hm in
example (n : ℕ) :
    Ext.{u} M N n ≃+ (Underlying.D (ring X) n).obj (homSheaf M N) :=
  HomExt.derived hm N n

-- Use any one Leray cover for the internal Hom.
include hm in
example {ι : Type u} {U : ι → Opens X} (hl : Leray (ab (homSheaf M N)) U) (n : ℕ) :
    Ext.{u} M N n ≃+ Hc (ab (homSheaf M N)) U n :=
  HomExt.leray hm hl n

-- In degree one we get the extension class directly from local splittings.
include hq h in
example {ι : Type u} {U : ι → Opens X} (hu : iSup U = ⊤) (s : Lifts C (𝟙 C.X₃) U) :
    HomExt.cech hq C.X₁ h.extClass =
      leg (ab (homSheaf C.X₃ C.X₁)).obj 1 hu (s.rep h hq).classOf :=
  HomExt.cech_extClass h hq hu s

-- H¹ classifies extensions up to isomorphism inducing both identities.
include hm in
example : Row.Classes M N ≃ SplittingClass.H M N :=
  HomExt.classification hm N

include hm in
example : Projective M ↔ ∀ N : Modules.Mod X, Subsingleton (SplittingClass.H M N) :=
  HomExt.projective_iff hm
