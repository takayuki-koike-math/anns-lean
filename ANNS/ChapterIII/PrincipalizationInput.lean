module

public import ANNS.ChapterIII.RestrictCenter

/-! # ANNS III.2.71. External principalization input of III.2.71, [BM1, Remark 1.8 and Theorem 1.10], [Wl, Theorem 2.0.3]. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
namespace ANNS.ChapterIII.ComplexGeometry

open AlgebraicGeometry ANNS.ChapterII ANNS.ChapterII.Ringed ComplexTangent Filter Set
open scoped Topology Manifold ContDiff Classical
open Coherence ANNS.ChapterII.SheafModules

variable {R T : LocRingSpC} {x : R.space} {U V W : Opens R.space} {n m k : ℕ}

namespace AnalyticGeometry

open QuotientCoherence (germAt germAt_res)

variable {A B : Set R.space} {D : Opens (H n)}

open LocalCoordinates

namespace Resolution

open LocRingSpC Modification Cartier Cartier.Pullback

attribute [local instance] OpenLift.incl_open

variable {S L : LocRingSpC} {φ : T ⟶ R} {ψ : S ⟶ T} {I : DefiningIdeal R}

/-- Output of the local construction before proving properness, the isomorphism off
the center and the divisor statement. -/
def LocalConstruction (I : DefiningIdeal R) (U : Opens R.space) : Prop :=
  ∃ (T : LocRingSpC) (π : T ⟶ R.restrict U) (n : ℕ), IsComplexManifold T ∧
    Steps π (restrict I U).support n ∧ Modules.Invertible (extendIdeal π (restrict I U)).asModule ∧
      Crossings.Simple T (π.val.base ⁻¹' (restrict I U).support)

/-- III.2.71 uses this construction near compact sets. There is no requirement
to choose the whole ambient space when the nonunit locus is compact. -/
def PrincipalizationInput : Prop :=
  ∀ {R : LocRingSpC} (_ : IsComplexManifold R) (I : DefiningIdeal R),
    I.IsCoherent → NonzeroOnComponents I → ∀ C : Set R.space, IsCompact C →
    ∃ U : Opens R.space, C ⊆ U ∧ LocalConstruction I U

/-- The identity gluing of III.2.72 for compact nonunit loci on a possibly
noncompact manifold. It is only needed in that case. -/
def PrincipalizationWithGluing : Prop :=
  ∀ {R : LocRingSpC} (_ : IsComplexManifold R) (I : DefiningIdeal R),
    I.IsCoherent → NonzeroOnComponents I → ∀ C : Set R.space, IsCompact C →
    ∃ U : Opens R.space, C ⊆ U ∧ (I.support ⊆ C → U = ⊤) ∧ LocalConstruction I U

theorem PrincipalizationWithGluing.local_input (b : PrincipalizationWithGluing) :
    PrincipalizationInput := by
  intro R h I hi hn C hc
  obtain ⟨U,hu,_,bU⟩ := b h I hi hn C hc
  exact ⟨U,hu,bU⟩

def Near (I : DefiningIdeal R) (U : Opens R.space) : Prop :=
  ∃ (T : LocRingSpC) (π : T ⟶ R.restrict U), LogResolution (restrict I U) π

theorem LocalConstruction.resolve (b : LocalConstruction I U)
    (h : IsComplexManifold R) (hi : I.IsCoherent) (hn : NonzeroOnComponents I) :
    Near I U := by
  obtain ⟨T,π,n,g,hs,hp,he⟩ := b
  have hf := (restrict_coherent h hi U).1
  have hd := (restrict_nonzero h hi hn U).dense (example_2_3_open h U) hf
  exact ⟨T,π,resolve_of_steps (analytic_support _ hf) hd g hs ⟨hp,he⟩⟩

theorem PrincipalizationInput.resolve (bm : PrincipalizationInput)
    (h : IsComplexManifold R) (hi : I.IsCoherent) (hn : NonzeroOnComponents I)
    (C : Set R.space) (hc : IsCompact C) :
    ∃ U : Opens R.space, C ⊆ U ∧ Near I U := by
  obtain ⟨U,hu,b⟩ := bm h I hi hn C hc
  exact ⟨U,hu,b.resolve h hi hn⟩

theorem theorem_2_71 (bm : PrincipalizationInput)
    (h : IsComplexManifold R) (hi : I.IsCoherent) (hn : NonzeroOnComponents I)
    (C : Set R.space) (hc : IsCompact C) :
    ∃ U : Opens R.space, C ⊆ U ∧ ∃ (T : LocRingSpC) (π : T ⟶ R.restrict U)
      (a : LogResolution (restrict I U) π),
        ∃! D : Cartier.Divisor T,
          (∃ hD : Effective D, extendIdeal π (restrict I U) = Twist.ideal hD) ∧
          Crossings.HasSNC (toWeil a.smooth D) := by
  obtain ⟨U,hu,T,π,a⟩ := bm.resolve h hi hn C hc
  exact ⟨U,hu,T,π,a,a.formula_168⟩

end Resolution

end AnalyticGeometry

end ANNS.ChapterIII.ComplexGeometry
