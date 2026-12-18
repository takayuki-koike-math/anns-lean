module

public import ANNS.ChapterIII.ComplexSpaceMaps
public import ANNS.ChapterIII.ComplexLineAtlas
public import ANNS.ChapterIII.ManifoldAnalyticSet
public import ANNS.ChapterIII.AtlasIsomorphisms
public import Mathlib.Analysis.Complex.CoveringMap

/-! # ANNS III.2.42. Finite maps and unramified holomorphic coverings -/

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

variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    {n m k : ℕ}

namespace Atlas

variable {A : Atlas X} {B : Atlas Y} {C : Atlas Z} {F : X → Y} {G : Y → Z}
    {x : X} {f g : X → ℂ}
variable {U V W : Opens X} {S T : Set X}

namespace Ramification

/-- No surjectivity condition is imposed on a finite holomorphic map. -/
def FiniteMap {R T : LocRingSpC} (f : R ⟶ T) : Prop :=
  IsProperMap f.val.base ∧ ∀ y, (f.val.base ⁻¹' {y}).Finite

theorem finite_morphism (hf : A.Regular B F) :
    FiniteMap (morphism hf) ↔ IsProperMap F ∧ ∀ y, (F ⁻¹' {y}).Finite := Iff.rfl

/-- At a point of the source there is a holomorphic local inverse on an open
neighborhood of its image. The two inverse equations are equations of germs. -/
def LocalIso (A : Atlas X) (B : Atlas Y) (F : X → Y) (x : X) : Prop :=
  A.RegularAt B F x ∧ ∃ g : Y → X, B.RegularAt A g (F x) ∧
    (∀ᶠ u in 𝓝 x, g (F u) = u) ∧ (∀ᶠ v in 𝓝 (F x), F (g v) = v)

def UnramifiedOn (A : Atlas X) (B : Atlas Y) (F : X → Y) (D : Set Y) : Prop :=
  IsOpen D ∧ IsCoveringMapOn F D ∧ ∀ x, F x ∈ D → LocalIso A B F x

def Sheets (F : X → Y) (D : Set Y) (q : ℕ) : Prop :=
  ∀ y ∈ D, (F ⁻¹' {y}).Finite ∧ (F ⁻¹' {y}).ncard = q

def Branched (A : Atlas X) (B : Atlas Y) (F : X → Y) (E : Set Y) (q : ℕ) : Prop :=
  ∃ hf : A.Regular B F, FiniteMap (morphism hf) ∧ Function.Surjective F ∧
    B.AnalyticSubset E ∧ E ≠ Set.univ ∧ Dense Eᶜ ∧ Dense (F ⁻¹' Eᶜ) ∧
      UnramifiedOn A B F Eᶜ ∧ Sheets F Eᶜ q

theorem LocalIso.injective_near (h : LocalIso A B F x) :
    ∃ S ∈ 𝓝 x, Set.InjOn F S := by
  obtain ⟨_,g,_,he,_⟩ := h
  exact ⟨{u | g (F u) = u},he,fun _ ha _ hb hab ↦
    Eq.trans (Eq.symm (show g (F _) = _ from ha)) ((congrArg g hab).trans hb)⟩

theorem LocalIso.lift {u : Z → X} {z : Z} (h : LocalIso A B F (u z))
    (hu : ContinuousAt u z) (he : C.RegularAt B (F ∘ u) z) : C.RegularAt A u z := by
  obtain ⟨_,g,hg,hl,_⟩ := h
  exact (hg.comp (F := F ∘ u) (x := z) he).congr (hu.eventually hl)

theorem LocalIso.section (h : LocalIso A B F x) {g : Y → X} (e : g (F x) = x)
    (hg : ContinuousAt g (F x)) (he : ∀ᶠ y in 𝓝 (F x), F (g y) = y) :
    B.RegularAt A g (F x) := by
  obtain ⟨_,f,hf,hl,_⟩ := h
  apply hf.congr
  filter_upwards [hg.eventually (by rw [e]; exact hl),he] with y hy hfy
  exact (congrArg f hfy.symm).trans hy

end Ramification

end Atlas

end ANNS.ChapterIII.ComplexGeometry
