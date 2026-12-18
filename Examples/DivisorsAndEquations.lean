import ANNS.ChapterIII.DivisorsAndEquations

noncomputable section

open CategoryTheory TopologicalSpace Set
open ANNS.ChapterII ANNS.ChapterII.Ringed ANNS.ChapterII.SheafModules
open ANNS.ChapterIII.ComplexGeometry
open ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry
open ANNS.ChapterIII.Coherence ANNS.ChapterIII.ComplexTangent
open AlgebraicGeometry AnalyticGeometry.Codimension AnalyticGeometry.Weil LocalEquation
open scoped Classical

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {R T : LocRingSpC} {A : Set R.space}

example (h : IsComplexManifold R) :
    IsPrimeDivisor R A ↔ Hypersurface R A ∧ Components.Irreducible R A :=
  on_manifold h

example (h : IsComplexSpace R) (D : Weil.Divisor R) :
    AnalyticSubset R (Weil.support D) := analytic_support h D

example (D : Weil.Divisor R) (K : Set R.space) (hk : IsCompact K) :
    (meeting D K).Finite := on_compact D hk

example (i : R ⟶ T) [LocallyRingedSpace.IsOpenImmersion i.val]
    (h : IsComplexSpace R) (k : IsComplexSpace T) (hd : ConstantDim T) (D : Weil.Divisor T) :
    Weil.support (Weil.restrict i h D) = i.val.base ⁻¹' Weil.support D :=
  support_restrict i h k hd D

example (ha : Hypersurface R A) (x : R.space) :
    ∃ U : Opens R.space, x ∈ U ∧ ∃ f : Sections R.space U,
      ∀ (V : Opens R.space) (i : V ≤ U), (vanishing R A).onOpen V = Ideal.span {cut i f} := by
  obtain ⟨U,hx,f,_,_,he,_⟩ := proposition_2_60 ha x
  exact ⟨U,hx,f,he⟩

example (ha : Hypersurface R A) {U : Opens R.space} {f g : Sections R.space U}
    (hf : Generates (vanishing R A) f) (hg : g ∈ (vanishing R A).onOpen U) :
    ∃! b, g = f * b := hf.quotient (hf.regular ha) hg
