module

public import Oka.AnalyticSpaceClosedOrder
public import Oka.ClosedQuotientCompact

/-! Reduced closed subspaces and uniform bounds for a difference of structures on the same set. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.AnalyticSpace
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf StalkRing RegularSequence AnalyticChart
variable {W X Y Z : AnalyticSpace}

namespace ClosedIdeal
variable (F G : ClosedIdeal X)

def reduced : ClosedIdeal X :=
  ⟨IdealFamily.radical X.T F.ideal,F.finite.radical_local X.T X.atlas⟩

theorem reduced_at (x : X) : F.reduced.ideal x = (F.ideal x).radical := rfl

theorem reduced_locus : F.reduced.locus = F.locus :=
  F.finite.zeros_radical X.T X.atlas

theorem le_reduced : F.ideal ≤ F.reduced.ideal := fun _ => Ideal.le_radical

theorem reduced_eq_iff : F.reduced = G.reduced ↔ F.locus = G.locus := by
  constructor
  · intro t
    rw [← reduced_locus F,← reduced_locus G,t]
  intro t
  apply ClosedIdeal.ext
  suffices IdealFamily.radical X.T F.ideal = IdealFamily.radical X.T G.ideal from congrFun this
  rw [F.finite.radical_eq X.T X.atlas,G.finite.radical_eq X.T X.atlas]
  exact congrArg (Components.along X.T) t

theorem le_of_locus (t : F.locus = G.locus) : F.ideal ≤ G.reduced.ideal := by
  rw [← (reduced_eq_iff F G).mpr t]
  exact le_reduced F

theorem power_near (t : F.locus = G.locus) (x : X) :
    ∃ n : ℕ, ∀ᶠ z in 𝓝 x, (F.ideal z) ^ n ≤ G.ideal z :=
  ClosedQuotient.exponent_near X.T G.ideal X.atlas F.finite G.finite (le_of_locus F G t x)

theorem power_compact (t : F.locus = G.locus) {K : Set X} (h : IsCompact K) :
    ∃ (U : Opens X) (n : ℕ), K ⊆ U ∧ ∀ x ∈ U, (F.ideal x) ^ n ≤ G.ideal x := by
  obtain ⟨U,n,u,b⟩ := ClosedQuotient.compact_power X.T G.ideal X.atlas G.finite h
  rw [← G.finite.radical_eq X.T X.atlas] at b
  exact ⟨U,n,u,fun x hx => (Ideal.pow_right_mono (le_of_locus F G t x) n).trans (b x hx)⟩
end ClosedIdeal
end Oka.Grauert.AnalyticSpace
