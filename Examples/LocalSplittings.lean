import ANNS.ChapterII.HomExtExtensions

open CategoryTheory TopologicalSpace ANNS ANNS.ChapterII

noncomputable section

open AlgebraicGeometry Ringed Ringed.Modules Ringed.InternalHom
open SplittingClass SheafModules.Obstruction
universe u
variable {X : RingedSpace.{u}} {M N : Modules.Mod X}
    {C : ShortComplex (Modules.Mod X)} (h : C.ShortExact)
    (hm : FiniteLocallyFree M) (hq : FiniteLocallyFree C.X₃)

-- The cover and the actual morphisms of restrictions both exist.
include h hq in
example : ∃ U : X → Opens X, iSup U = ⊤ ∧ Nonempty (Lifts C (𝟙 C.X₃) U) :=
  exists_lifts h hq (𝟙 C.X₃)

variable {ι : Type u} {U : ι → Opens X} (hu : iSup U = ⊤)
    (s : Lifts C (𝟙 C.X₃) U) {D : Opens X}

-- The kernel map sends each edge to the SECOND lift minus the first.
example (i j : ι) (a : D ≤ U i) (b : D ≤ U j) :
    s.difference h hq i j a b ≫ C.f.over D = s.restrict j b - s.restrict i a :=
  s.difference_comp h hq i j a b

-- Correct on the same cover. Neither Leray nor paracompactness is needed.
include hu in
example : s.Correctable h hq ↔ Nonempty C.Splitting :=
  Lifts.split_iff h hq hu s

-- A chosen global splitting gives all others by adding a kernel morphism.
include h in
example (b : C.Splitting) :
    (C.X₃ ⟶ C.X₁) ≃ {t : C.X₃ ⟶ C.X₂ // t ≫ C.g = 𝟙 C.X₃} :=
  solutions h b.s b.s_g
