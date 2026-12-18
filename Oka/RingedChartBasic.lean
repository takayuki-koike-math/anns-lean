module

public import Oka.RingedArrowScalars
public import Oka.GermFamilyGlue

/-! Open charts of sheaves of rings and the cofinality of inverse images among their open neighborhoods. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Ringed
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf StalkRing
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {R : TopCat.Sheaf RingCat.{0} (TopCat.of X)}
variable {S : TopCat.Sheaf RingCat.{0} (TopCat.of Y)}
variable {f : TopCat.of X ⟶ TopCat.of Y} {σ : Ringed.Arrow R S f}
variable {U V W : Opens X} {P Q L : Opens Y} {x : X}

structure OpenChart (σ : Arrow R S f) : Prop where
  embedding : Topology.IsOpenEmbedding f
  sections : ∀ P : Opens Y, (P : Set Y) ⊆ Set.range f → Function.Bijective (pull σ P)

namespace OpenChart

variable (e : OpenChart σ)
include e

theorem image (U : Opens X) : ∃ P : Opens Y, (P : Set Y) ⊆ Set.range f ∧ U = pre f P := by
  refine ⟨⟨f '' U,e.embedding.isOpenMap _ U.isOpen⟩,Set.image_subset_range f U,?_⟩
  ext x
  exact ⟨fun h => ⟨x,h,rfl⟩,fun ⟨y,h,k⟩ => e.embedding.injective k ▸ h⟩

theorem smaller (l : U ≤ pre f P) :
    ∃ Q : Opens Y, Q ≤ P ∧ (Q : Set Y) ⊆ Set.range f ∧ U = pre f Q := by
  obtain ⟨Q,h,rfl⟩ := e.image U
  refine ⟨Q,?_,h,rfl⟩
  intro y hy
  obtain ⟨x,rfl⟩ := h hy
  exact l hy

theorem near (hx : f x ∈ P) :
    ∃ Q : Opens Y, Q ≤ P ∧ f x ∈ Q ∧ (Q : Set Y) ⊆ Set.range f := by
  obtain ⟨Q,l,h,k⟩ := e.smaller (le_refl (pre f P))
  exact ⟨Q,l,show x ∈ pre f Q from k ▸ (show x ∈ pre f P from hx),h⟩

theorem lift (a : Coeff R U) : ∃ (P : Opens Y) (h : U = pre f P) (b : Coeff S P),
    ρ R (le_of_eq h) (pull σ P b) = a := by
  obtain ⟨P,h,rfl⟩ := e.image U
  obtain ⟨b,rfl⟩ := (e.sections P h).surjective a
  exact ⟨P,rfl,b,ρ_id _⟩
end OpenChart
end Oka.Grauert.Ringed
