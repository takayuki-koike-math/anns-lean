import ANNS.ChapterIII.ProperModifications

open CategoryTheory ANNS.ChapterII ANNS.ChapterII.Ringed ANNS.ChapterIII.ComplexGeometry
open AnalyticGeometry AnalyticGeometry.Modification PointBlowup

variable {R S T : LocRingSpC} {x : R.space} {n : ℕ} {φ : T ⟶ R} {ψ : S ⟶ T}

example (h : IsComplexManifold R) (hp : h.chart.dimension x = n+1) :
    Over (blowdown h hp) {x} := blowdown_over h hp

example (g : FiniteModification ψ) (f : FiniteModification φ) :
    FiniteModification (ψ ≫ φ) := g.comp f

example (g : FiniteModification ψ) (f : FiniteModification φ)
    (k : IsComplexManifold S) (D : Cartier.Divisor R) :
    Cartier.Pullback.CanPull (ψ ≫ φ) D := all_divisors (g.comp f).proper k D
