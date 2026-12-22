import ANNS.ChapterIII.PluripolarRemoval

open ANNS.ChapterIII ANNS.ChapterIII.ComplexGeometry Filter Set
open ANNS.ChapterIII.ComplexGeometry.Atlas
open scoped Topology

variable {X : Type} [TopologicalSpace X] {A : Atlas X} {E : Set X}

example (he : A.Pluripolar E) (hc : IsClosed E) {u : X → WithBot ℝ}
    (hu : A.PshOn u Eᶜ) (hb : Removal.BoundedAboveNear E u) :
    A.PshOn (fun x ↦ limsup u (𝓝[Eᶜ] x)) univ :=
  Removal.psh_extension he hc hu hb

example (he : A.Pluripolar E) (hc : IsClosed E) {f : X → ℂ}
    (hf : A.PluriharmonicOn f Eᶜ) (hb : Removal.BoundedNear E f) :
    ∃! g, A.PluriharmonicOn g univ ∧ EqOn g f Eᶜ :=
  lemma_2_94_pluriharmonic he hc hf hb

example [ConnectedSpace X] (he : A.Pluripolar E) (hc : IsClosed E) : IsConnected Eᶜ :=
  remark_2_95 he hc
