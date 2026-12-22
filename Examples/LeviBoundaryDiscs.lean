import ANNS.ChapterIII.LeviBoundaryDiscs

set_option maxHeartbeats 1700000
set_option synthInstance.maxHeartbeats 230000

noncomputable section
open ANNS.ChapterIII ComplexTangent ComplexGeometry TopologicalSpace Set
open Cartan Cartan.Boundary Cartan.Boundary.Concavity

example {m : ℕ} {Ω : Opens (H (m+1))} {x : H (m+1)} {ρ : H (m+1) → ℝ}
    {r : Fin m → ℝ} (s : Side Ω ρ x) (l : Hypersurface.IsEigenlist ρ x r)
    {i : Fin m} (k : r i < 0) : ¬DomainConvex Ω :=
  Supporting.negative_not_convex s l k

variable {X : Type} [TopologicalSpace X] {A : Atlas X} {U W : Opens X}

example (d : NegativeBoundary A U) : DiscBoundary A U := d.discs

example (d : NegativeBoundary A U) (u : (U : Set X).Nonempty)
    (k : IsCompact (closure (U : Set X))) (i : closure (U : Set X) ⊆ W)
    (c : IsPreconnected (W : Set X)) {f : X → ℂ} (h : ∀ y ∈ W, A.Good f y) :
    ∃ t : ℂ, ∀ y ∈ W, f y = t :=
  d.constant u k i c h
