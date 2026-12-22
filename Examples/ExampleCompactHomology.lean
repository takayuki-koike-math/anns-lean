import ANNS.ChapterIII.CompactHomologyGeneral

/-! Examples for the homology assertion of III.2.56. -/

noncomputable section

open Set
open ANNS.ChapterII.Ringed ANNS.ChapterIII ANNS.AlgebraicTopology
open ComplexGeometry ComplexGeometry.AnalyticGeometry

variable {R : LocRingSpC} {A : Set R.space}

/-- The application in the lecture notes. -/
example (h : IsComplexManifold R) (ha : AnalyticSubset R A)
    (hc : IsCompact A) (q : ℕ) : Module.Finite ℤ (IntegralSingularHomology A q) :=
  compact_homology_manifold h ha hc q

/-- Even the ambient complex space may be singular. -/
example (h : IsComplexSpace R) (ha : AnalyticSubset R A)
    (hc : IsCompact A) (q : ℕ) : Module.Finite ℤ (IntegralSingularHomology A q) :=
  compact_homology_2_56 h ha hc q

example (h : IsComplexSpace R) (ha : AnalyticSubset R A) : LocallyContractibleSpace ↥A :=
  locally_contractible_subset h ha

example (h : IsComplexSpace R) [CompactSpace R.space] (q : ℕ) :
    Module.Finite ℤ (IntegralSingularHomology R.space q) :=
  finite_homology_space h q

/-- A compact subset can be topologically wild. Its image in an open set
of a complex space is nevertheless finitely generated. -/
example (h : IsComplexSpace R) {K V : Set R.space} (hk : IsCompact K) (hv : IsOpen V)
    (i : K ⊆ V) (q : ℕ) :
    FiniteHomology.FiniteImage ((FiniteHomology.integral q).map
      (TopCat.ofHom (ContinuousMap.inclusion i))) := by
  let := h.hausdorff
  let := remark_2_30 h
  exact (FiniteHomology.image_iff i q).mp
    (FiniteHomology.compact_image_lc (locally_contractible_space h) q V hv K hk i)

/-- The topological result applies without any complex structure. -/
example {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X]
    (h : LocallyContractibleSpace X) (q : ℕ) : Module.Finite ℤ (IntegralSingularHomology X q) :=
  FiniteHomology.locally_contractible h q
