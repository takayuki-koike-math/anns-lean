import ANNS.ChapterII.InternalHomLongExact
import ANNS.ChapterII.InternalHomRestricted

open CategoryTheory TopologicalSpace ANNS ANNS.ChapterII

noncomputable section

open Ringed Ringed.Modules Ringed.InternalHom

-- Sections of the internal Hom are actual morphisms of restricted modules.
example {X : AlgebraicGeometry.RingedSpace} (U : Opens X) (M N : Modules.Mod X) :
    (M.over U ⟶ N.over U) ≃ (homSheaf M N).val.obj (Opposite.op U) :=
  localHom M N U

-- The target need only be finite locally free.
example {X : TopCat.{0}} [T2Space X] [ParacompactSpace X]
    (C : ShortComplex (Modules.Mod (space (Functions.continuous X))))
    (hs : C.ShortExact) (h : FiniteLocallyFree C.X₃) :
    ∃ s : C.X₃ ⟶ C.X₂, s ≫ C.g = 𝟙 C.X₃ :=
  proposition_3_108_sequence _ (FunctionRegularity.continuous_partitions X) h hs
