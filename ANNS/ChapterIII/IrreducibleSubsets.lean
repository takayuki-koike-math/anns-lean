module

public import ANNS.ChapterIII.IrreducibleReduction
public import ANNS.ChapterIII.OkaSpaceAtlas
public import Oka.AnalyticSetsDense

/-! # ANNS III.2.45. ANNS and Oka use the same irreducibility and maximality tests -/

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

namespace Components

open Reduction

variable {E F Z : Set R.space} {p : R.space}

def Irreducible (R : LocRingSpC) (E : Set R.space) : Prop :=
  E.Nonempty ∧ ∀ A B, AnalyticSubset R A → AnalyticSubset R B →
    E ⊆ A ∪ B → E ⊆ A ∨ E ⊆ B

def parts (R : LocRingSpC) (E : Set R.space) : Set (Set R.space) :=
  {Z | AnalyticSubset R Z ∧ Irreducible R Z ∧ Z ⊆ E}

def components (R : LocRingSpC) (E : Set R.space) : Set (Set R.space) :=
  {Z | Maximal (· ∈ parts R E) Z}

theorem whole : Irreducible R univ ↔ Branches.GloballyIrreducible R := by
  constructor
  · rintro ⟨hn,he⟩
    refine ⟨⟨hn.choose⟩,fun A B ha hb h ↦ ?_⟩
    exact (he A B ha hb h.ge).imp univ_subset_iff.mp univ_subset_iff.mp
  rintro ⟨⟨p⟩,he⟩
  exact ⟨⟨p,trivial⟩,fun A B ha hb h ↦
    (he A B ha hb (univ_subset_iff.mp h)).imp Eq.ge Eq.ge⟩

theorem oka_irreducible (h : IsComplexSpace R) (hr : Reduced R) :
    Irreducible R E ↔ Oka.Grauert.AnalyticSets.Irreducible
      (ReducedFunctions.functions h hr) E := Iff.rfl

theorem oka_components (h : IsComplexSpace R) (hr : Reduced R) :
    components R E = Oka.Grauert.AnalyticSets.components
      (ReducedFunctions.functions h hr) E := rfl

theorem irreducible_preimage (h : IsComplexSpace R) :
    Irreducible (object R) (topology R ⁻¹' E) ↔ Irreducible R E := by
  let e := topology R
  constructor
  · rintro ⟨⟨p,hp⟩,ht⟩
    refine ⟨⟨e p,hp⟩,fun A B ha hb hi ↦ ?_⟩
    have sub : e ⁻¹' E ⊆ e ⁻¹' A ∪ e ⁻¹' B := fun _ hx ↦ hi hx
    have ran : E ⊆ Set.range e := fun y _ ↦ e.surjective y
    exact (ht _ _ ((Reduction.analytic_iff h).mpr ha) ((Reduction.analytic_iff h).mpr hb)
      sub).imp (preimage_subset_preimage_iff ran).mp
        (preimage_subset_preimage_iff ran).mp
  rintro ⟨⟨p,hp⟩,ht⟩
  refine ⟨⟨e.symm p,by change e (e.symm p) ∈ E; rwa [e.apply_symm_apply]⟩,?_⟩
  intro A B ha hb hi
  have sub : E ⊆ e '' A ∪ e '' B := by
    rw [← Set.image_union,← Set.image_preimage_eq E e.surjective]
    exact image_mono hi
  have back (S : Set (object R).space) (hs : E ⊆ e '' S) : e ⁻¹' E ⊆ S :=
    fun z hz ↦ e.injective.mem_set_image.mp (hs hz)
  exact (ht _ _ (analytic_image h ha) (analytic_image h hb) sub).imp (back A) (back B)

end Components

end AnalyticGeometry

end ANNS.ChapterIII.ComplexGeometry
