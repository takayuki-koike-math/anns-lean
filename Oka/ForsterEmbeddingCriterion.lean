module

public import Oka.ForsterEmbedding
public import Oka.AnalyticSpaceLocallyClosed
public import Oka.SteinFinite

/-! A closed embedding into a finite-dimensional affine space exists precisely for Stein spaces of bounded local embedding dimension. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Forster
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer AnalyticSheaf Stein AnalyticSpace StalkRing RegularSequence SteinFactor AnalyticGerm
variable {X Y Z : AnalyticSpace} {I J : Type} [Fintype I] [Fintype J]
variable {d : ℕ} {U W : Opens X} {V : Opens (Coordinates.space I)}

theorem stein_of_closed {f : X ⟶ Y} (h : ClosedImmersion f) (H : IsStein Y.A) :
    IsStein X.A :=
  SteinFactor.finite_stein X.atlas Y.atlas f.hol h.proper
    (UnitMap.finite_of_injective f h.proper h.closed.injective) H

theorem charts_of_closed {f : X ⟶ Coordinates.space I} (h : ClosedImmersion f) :
    ChartsLE X (Fintype.card I) := by
  intro x
  let U : Opens X := ⊤
  let i := OpenPart.inclusion U
  have t := OpenPart.immersion U
  have e : Topology.IsEmbedding (i ≫ f).base :=
    h.closed.toIsEmbedding.comp t.embedding.toIsEmbedding
  have l (p : U) : Function.Surjective ((i ≫ f).stalkMap p) := by
    intro s
    obtain ⟨a,rfl⟩ := (t.stalk p).surjective s
    obtain ⟨b,rfl⟩ := h.onto (i.base p) a
    exact ⟨b,comp_stalk i f p b⟩
  obtain ⟨V,j,k,_⟩ := closed_into_open (i ≫ f) e l
  exact ⟨U,trivial,I,inferInstance,le_rfl,V,j,k⟩

theorem embedding_iff (X : AnalyticSpace) :
    (∃ (n : ℕ) (f : X ⟶ Coordinates.space (Fin n)), ClosedImmersion f) ↔
      IsStein X.A ∧ ∃ d : ℕ, ChartsLE X d := by
  constructor
  · rintro ⟨n,f,h⟩
    exact ⟨stein_of_closed h (euclidean_stein _),_,charts_of_closed h⟩
  · rintro ⟨h,d,t⟩
    exact ⟨_,embedding h t⟩
end Oka.Grauert.Forster
