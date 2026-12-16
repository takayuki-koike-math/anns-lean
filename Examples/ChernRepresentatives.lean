import ANNS.ChapterII.ContinuousChernRepresentatives

open CategoryTheory TopologicalSpace ANNS.ChapterII OrderedCech OrderedCech.Comparison OrderedCech.TopologicalComparison ExponentialSequence
noncomputable section
attribute [local instance] has_ext

variable {X : TopCat.{0}} [T2Space X] [ParacompactSpace X] {ι : Type}
    {U : ι → Opens X} (hu : iSup U = ⊤)

-- Realize any integral degree-two class on an actual cover.
example (z : Hs (GX X ℤ) 2) :
    ∃ (D : Cover X) (g : A (units X) D.family 1) (hg : d (units X) D.family 1 g = 0),
      firstChern D.total g hg = z := firstChern_surj z

-- The quotient line is trivial precisely when the two classes coincide.
example (g k : A (units X) U 1) (hg : d (units X) U 1 g = 0) (hk : d (units X) U 1 k = 0) :
    firstChern hu (g-k) (by rw [map_sub,hg,hk,sub_self]) = 0 ↔
      ∃ b : A (units X) U 0, d (units X) U 0 b = g-k := by
  rw [firstChern_sub hu g k hg hk,sub_eq_zero,firstChern_eq_iff]
