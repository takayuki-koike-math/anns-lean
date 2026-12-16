import ANNS.ChapterII.CompactNeighborhoodEquality

open CategoryTheory TopologicalSpace ANNS.ChapterII OrderedCech OrderedCech.Comparison
noncomputable section
attribute [local instance] has_ext
universe u

variable {X : TopCat.{u}} [T2Space X] {Z : Set X} (hZ : IsCompact Z)
    (F : AbSheaf X) (q : ℕ)

include hZ

-- Extend a cohomology class to an open neighborhood, in every degree.
example (y : Hs (Trace.inv Z F) q) :
    ∃ (V : Opens X) (h : Z ⊆ (V : Set X)) (x : Along.ambient F V q), Along.theta h F q x = y :=
  Along.onto hZ F q y

-- Two extensions of the same class agree after restriction to a smaller open.
example {U V : Opens X} (hu : Z ⊆ (U : Set X)) (hv : Z ⊆ (V : Set X))
    (x : Along.ambient F U q) (y : Along.ambient F V q)
    (e : Along.theta hu F q x = Along.theta hv F q y) :
    ∃ (W : Opens X) (_ : Z ⊆ (W : Set X)) (i : W ≤ U) (j : W ≤ V),
      Along.restriction i x = Along.restriction j y :=
  (Along.theta_eq_iff hZ hu hv x y).mp e
