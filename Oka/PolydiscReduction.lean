module

public import Oka.ClosedComposition

/-! Reduction of the proper mapping theorem to a finite-dimensional polydisc as target. No smoothness, global embedding or dimension bound on the original target is needed. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Stein AnalyticSheaf Transfer Stein.Open Montel
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {A : Functions X} {B : Functions Y}
variable {f : TopCat.of X ⟶ TopCat.of Y} {p : Y} {V W U : Opens Y}
variable {M : SheafOfModules.{0} A.R}
open Cartan
variable [T2Space X] [LocallyCompactSpace X] [SecondCountableTopology X]
variable [T2Space Y] [LocallyCompactSpace Y] [SecondCountableTopology Y]
variable (g : Map A B f) (a : Atlas A) (b : Atlas B)
variable (hf : IsProperMap f) (hM : Coherent A.R M)


namespace Poly

omit [T2Space Y] [LocallyCompactSpace Y] [SecondCountableTopology Y] in
open Cartan.Sec in
theorem inner_span (H : IsStein B) (P : Piece B) {L : SheafOfModules.{0} B.R}
    (hm : Coherent P.baseRing (P.pushed H L)) :
    ∃ (I : Type) (_ : Fintype I) (g : I → Transfer.Sec L P.inner), Stein.Spans L g := by
  obtain ⟨Y,i,hy,I,fi,w,hw⟩ := (on_brick P.D P.brick).1 hm
    (by rw [region_top]; exact P.room') (all _) (Cartan.Sec.all_finite hm.1)
  exact ⟨I,fi,_,Stein.Spans.restrict (P.spans_up H w hw) (P.inner_sub hy)⟩

omit [T2Space Y] in
theorem reflect (H : IsStein B) {L : SheafOfModules.{0} B.R}
    (h : ∀ P : Piece B, Coherent P.baseRing (P.pushed H L)) : Coherent B.R L := by
  constructor
  · apply Thickening.finite_of
    intro p
    obtain ⟨P,hp⟩ := H.piece (isCompact_singleton (x := p))
    obtain ⟨I,fi,w,hw⟩ := inner_span H P (h P)
    refine ⟨P.inner,hp (mem_singleton _),I,fi,w,?_⟩
    intro D i t z hz
    obtain ⟨T,k,ht,c,hc⟩ := hw i t z hz
    exact ⟨T,k,ht,(Submodule.mem_span_range_iff_exists_fun _).mpr ⟨c,hc⟩⟩
  · intro D n φ
    apply kernel_of_solved
    intro p hp
    obtain ⟨P,he⟩ := H.piece (isCompact_singleton (x := p))
    exact P.solved_up H (h P) _ hp (P.inner_le (he (mem_singleton _)))

/-- Only the target varies through polydiscs. The map is proper and the
source has a Stein basis, with no assumption on fibre dimensions. -/
def DiscCase : Prop :=
  ∀ {T : Type} [TopologicalSpace T] [T2Space T] [LocallyCompactSpace T]
    [SecondCountableTopology T] {E : Functions T} {I : Type} [Fintype I] (r : I → ℝ)
    {u : TopCat.of T ⟶ TopCat.of (polydisc (0 : I → ℂ) r)}
    (v : Map E (manifold (I → ℂ) (polydisc (0 : I → ℂ) r)) u),
    Atlas E → IsProperMap u → ∀ {L : SheafOfModules.{0} E.R}, Coherent E.R L →
    ∀ q : ℕ, Coherent _ (imageModule v q L)

include a hf hM in
theorem stein (h : DiscCase) (H : IsStein B) (q : ℕ) :
    Coherent B.R (imageModule g q M) := by
  apply reflect H
  intro P
  let _ := (pre f P.outer).isOpen.locallyCompactSpace
  have h' : IsProperMap (Locality.part f P.outer ≫ P.map) :=
    (proper P).comp (Locality.sub_proper hf P.outer)
  apply coherent_via_iso (push_iso g P H M q)
  exact h P.R (composite g P H) (Locality.sub_atlas a _) h' (Open.coherent _ hM) q
end Poly

include a b hf hM in
theorem proper_of_polydisc (h : Poly.DiscCase) (q : ℕ) :
    Coherent B.R (((direct g.ringMap).rightDerived q).obj M) := by
  apply coherent_of_basis
  intro p D hp
  obtain ⟨U,i,hu,hs⟩ := b p D hp
  let _ := U.isOpen.locallyCompactSpace
  let _ := (pre f U).isOpen.locallyCompactSpace
  refine ⟨U,i,hu,coherent_via_iso (Locality.open_base_change g.ringMap U M q) ?_⟩
  exact Poly.stein (Locality.sub_map g U) (Locality.sub_atlas a _)
    (Locality.sub_proper hf U) (Open.coherent _ hM) h hs q

end Oka.Grauert
