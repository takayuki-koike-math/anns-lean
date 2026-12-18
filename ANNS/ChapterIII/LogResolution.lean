module

public import ANNS.ChapterIII.Principalization
public import ANNS.ChapterIII.SequenceOver

/-! # ANNS III.2.71. Log resolutions and all assertions of (168) for a given principalization. -/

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

open Crossings

structure LogResolution (I : DefiningIdeal R) (φ : T ⟶ R) : Prop where
  smooth : IsComplexManifold T
  steps : ∃ n, Steps φ I.support n
  proper : Over φ I.support
  principal : Principalized I φ

theorem resolve_of_steps (hi : AnalyticSubset R I.support) (hd : Dense I.supportᶜ)
    (g : IsComplexManifold T) (a : Steps φ I.support n) (p : Principalized I φ) :
    LogResolution I φ :=
  ⟨g,⟨n,a⟩,a.over hi hd,p⟩

theorem LogResolution.off (a : LogResolution I φ) :
    ∃ e : T.restrict (Modification.above φ a.proper.analytic) ≅ R.restrict (outside a.proper.analytic),
      e.hom ≫ inclusion R (outside a.proper.analytic) =
        inclusion T (Modification.above φ a.proper.analytic) ≫ φ := a.proper.off

theorem LogResolution.formula_168 (a : LogResolution I φ) :
    ∃! D : Cartier.Divisor T, (∃ hD : Effective D, extendIdeal φ I = Twist.ideal hD) ∧
      HasSNC (toWeil a.smooth D) := (principalized_iff a.smooth).mp a.principal

theorem LogResolution.support (a : LogResolution I φ) {D : Cartier.Divisor T}
    (hD : DefinesIdeal (extendIdeal φ I) D) :
    Weil.support (toWeil a.smooth D) = φ.val.base ⁻¹' I.support := by
  rw [← hD.support,extend_support]

theorem LogResolution.exceptional (a : LogResolution I φ) {D : Cartier.Divisor T}
    (hD : DefinesIdeal (extendIdeal φ I) D) :
    ExceptionalLocus φ ⊆ Weil.support (toWeil a.smooth D) ∧
      Simple T (Weil.support (toWeil a.smooth D) ∪ ExceptionalLocus φ) := by
  rw [a.support hD]
  have e := away_exceptional a.proper.away
  rw [union_eq_self_of_subset_right e]
  exact ⟨e,a.principal.normal⟩

theorem LogResolution.monomial (a : LogResolution I φ) {y : T.space}
    (hy : φ.val.base y ∈ I.support) : Monomial (extendIdeal φ I) y :=
  a.principal.monomial hy

theorem LogResolution.post_iso (a : LogResolution I φ)
    {J : DefiningIdeal S} {u : R ⟶ S}
    (hj : AnalyticSubset S J.support) (hd : Dense J.supportᶜ)
    (e : I = extendIdeal u J) (hu : Over u ∅) :
    LogResolution J (φ ≫ u) := by
  subst I
  obtain ⟨n,t⟩ := a.steps
  rw [extend_support] at t
  have p := a.proper
  rw [extend_support] at p
  have h' : Over u J.support := hu.enlarge hj hd (empty_subset _)
  exact ⟨a.smooth,⟨_,(Steps.iso hu).comp t⟩,
    p.comp h' h'.analytic h'.downstairs subset_rfl subset_rfl,
    by
      have he := a.principal
      refine ⟨by rw [extend_comp]; exact he.invertible,?_⟩
      have hs := he.normal
      rw [extend_support] at hs
      exact hs⟩

end Resolution

end AnalyticGeometry

end ANNS.ChapterIII.ComplexGeometry
