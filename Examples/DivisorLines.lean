import ANNS.ChapterIII.DivisorLines

noncomputable section

open CategoryTheory TopologicalSpace
open ANNS.ChapterII ANNS.ChapterII.Ringed ANNS.ChapterIII.ComplexGeometry
open AnalyticGeometry AnalyticGeometry.Principal AnalyticGeometry.Fractions
open AnalyticGeometry.Cartier.Twist

variable {R : LocRingSpC} {U : Opens R.space} {D : Cartier.Divisor R}

-- The sheaf and the canonical section can be used before choosing charts.
example : Modules.Invertible (sheaf D) := rank D

example : (∃ s : O D ⊤, s.val = sigma D) ↔ Cartier.Effective D := canonical_iff D

example (hD : Cartier.Effective D) : (ideal hD).asModule ≅ sheaf D⁻¹ := idealIso hD

example (h : IsComplexManifold R) (L : Weil.Divisor R) [ConnectedSpace U] (s : M R U) :
    s ∈ sections (Cartier.ofWeil h L) U ↔
      s = 0 ∨ ∃ f : (M R U)ˣ, f.val = s ∧ Weil.Effective (divisorOn h f + restrictTo h U L) :=
  connected h L s

-- On a charted manifold division by the canonical section has the displayed inverse.
example {X : Type} [TopologicalSpace X] {A : Atlas X} (J : Cartier.Divisor A.object)
    (hJ : Cartier.Effective J) :
    (divide J ⊤ (bundleSection J hJ)).val = sigma J := divide_canonical J hJ

example : (ideal (Multiplicity.eff 1)).atPoint Multiplicity.center <
    (ideal (Multiplicity.eff 0)).atPoint Multiplicity.center :=
  Multiplicity.proper_containment
