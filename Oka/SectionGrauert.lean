module

public import Oka.CutHolomorphic

/-! Grauert's theorem from an absolute condition on ordinary sections of the source sheaf. The base, augmented cycles and cohomology impose no extra analytic conditions. -/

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





namespace Cut

omit [SecondCountableTopology X] [LocallyCompactSpace Y] [SecondCountableTopology Y] in
include a hf in
theorem input_of_sections {sm : Smooth B} (R : Base sm) (h : Analytic A M) :
    ∀ p, ∃ C : PairCover A f p, Input sm C g M := by
  obtain ⟨T,hc,hd⟩ := h
  intro p
  obtain ⟨C⟩ := pairCover a hf p
  exact ⟨C,input (S := T.induced sm g) R C hc hd⟩

section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
variable {I : Type} [Fintype I] {D : Opens (I → ℂ)}
variable {u : TopCat.of X ⟶ TopCat.of D}

include a hM in
theorem disc (v : Map A (manifold (I → ℂ) D) u) (hu : IsProperMap u)
    (h : Analytic A M) (q : ℕ) :
    Coherent _ (imageModule v q M) := by
  let _ := D.isOpen.locallyCompactSpace
  exact of_graph v (Poly.atlas D) (localCuts D) hM
    (input_of_sections v a hu (polydiscBase D) h) q

end

/-- The two restrictions of the source correspond to a Stein open in the
target followed by an embedding of a smaller open in a polydisc. -/
def OnOpens (A : Functions X) (M : SheafOfModules.{0} A.R) : Prop :=
  ∀ (U : Opens X) (W : Opens U),
    Analytic (onOpen (onOpen A U) W) (restrict W (restrict U M))

end Cut

namespace Poly
include a hf hM in
theorem stein_sections (H : IsStein B)
    (h : ∀ W, Cut.Analytic (onOpen A W) (restrict W M)) (q : ℕ) :
    Coherent B.R (imageModule g q M) := by
  apply reflect H
  intro P
  let _ := (pre f P.outer).isOpen.locallyCompactSpace
  have h' : IsProperMap (Locality.part f P.outer ≫ P.map) :=
    (proper P).comp (Locality.sub_proper hf P.outer)
  apply coherent_via_iso (push_iso g P H M q)
  exact Cut.disc (Locality.sub_atlas a _) (Open.coherent _ hM) (composite g P H) h' (h _) q

end Poly

include a b hf hM in
theorem proper_of_sections (h : Cut.OnOpens A M) (q : ℕ) :
    Coherent B.R (((direct g.ringMap).rightDerived q).obj M) := by
  apply coherent_of_basis
  intro p D hp
  obtain ⟨U,i,hu,hs⟩ := b p D hp
  let _ := U.isOpen.locallyCompactSpace
  let _ := (pre f U).isOpen.locallyCompactSpace
  refine ⟨U,i,hu,coherent_via_iso (Locality.open_base_change g.ringMap U M q) ?_⟩
  exact Poly.stein_sections (Locality.sub_map g U) (Locality.sub_atlas a _)
    (Locality.sub_proper hf U) (Open.coherent _ hM) hs (h _) q

def SectionCase : Prop :=
  ∀ {X : Type} [TopologicalSpace X] [T2Space X] [LocallyCompactSpace X]
    [SecondCountableTopology X] {A : Functions X}, Atlas A →
    ∀ {M : SheafOfModules.{0} A.R}, Coherent A.R M → Cut.Analytic A M

theorem general_of_sections (h : SectionCase) : GeneralCase := by
  apply general_of_graph
  intro T _ _ _ _ E I _ r u v a hu L hL
  exact Cut.input_of_sections v a hu (Cut.polydiscBase _) (h a hL)

end Oka.Grauert
