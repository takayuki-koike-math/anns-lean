import ANNS.ChapterIII.QuadraticCone

open TopologicalSpace
open ANNS.ChapterIII.ComplexGeometry ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry
open QuadraticCone QuadraticCone.SmoothPart

example : Codimension.codim X (Reduction.singular X) = 2 := singular_codim

example : fromCartier ⊤ doubleLine = fromWeil ⊤ ((2 : ℤ) • D) := div_x ⊤

example {Ω : Opens X.space} (h : vertex ∈ Ω) : ¬ ComesFrom Ω D := obstruction_weil h

example {Ω : Opens X.space} (h : vertex ∈ Ω) (m : ℤ) :
    ComesFrom Ω (m • D) ↔ 2 ∣ m := index_two h m

example (Ω : Opens X.space) : QCartier Ω D := q_cartier Ω
