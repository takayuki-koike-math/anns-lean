module

public import ANNS.ChapterIII.IdentitySource

/-! # ANNS III.2.72. Local representatives of a restriction-stable test on maps to a base -/

@[expose] public section
noncomputable section

namespace ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.LimitGluing

open CategoryTheory TopologicalSpace AlgebraicGeometry
open ANNS.ChapterII.Ringed

/-- A test on maps to a fixed base, preserved by restricting the source. -/
structure Test (R : LocRingSpC) where
  accepts : ∀ {T : LocRingSpC}, (T ⟶ R) → Prop
  restrict : ∀ {S T : LocRingSpC} (i : S ⟶ T) [LocallyRingedSpace.IsOpenImmersion i.val]
    {f : T ⟶ R}, accepts f → accepts (i ≫ f)

variable {R : LocRingSpC}

/-- A representative on one open set of the base. Every accepted map from
a complex space with image in this region lifts uniquely through the projection. -/
structure Piece (I : Test R) where
  region : Opens R.space
  obj : LocRingSpC
  proj : obj ⟶ R
  complex : IsComplexSpace obj
  inside : ∀ x, proj.val.base x ∈ region
  inv : I.accepts proj
  universal : ∀ {T : LocRingSpC} (f : T ⟶ R), IsComplexSpace T →
    I.accepts f → (∀ x, f.val.base x ∈ region) →
    ∃! g : T ⟶ obj, g ≫ proj = f

/-- Properness over the region represented by a single piece. -/
def Piece.Proper {I : Test R} (P : Piece I) : Prop :=
  ∀ K : Set R.space, K ⊆ P.region → IsCompact K → IsCompact (P.proj.val.base ⁻¹' K)

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.LimitGluing
