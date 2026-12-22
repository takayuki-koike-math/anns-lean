import ANNS.ChapterIII.FlatHodgeDecomposition

set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 240000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

noncomputable section

open ANNS.ChapterIII.ComplexGeometry HolBundle Presentation Hodge

variable {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
    {A : Atlas X} {n r : ℕ} {b : A.Pure n} (g : Fundamental.Metric b) (hg : g.Kahler)
    (E : Object A r) (u : E.data.IsUnitaryFlat) (p q k : ℕ)

open DeRham

example : DeRham.Group u k ≃ₗ[ℂ] DolPieces E.data k :=
  (decomposition g u hg k).symm

example : (flatAbelian u b).H k ≃+ DeRham.Group u k :=
  abelianComparison u b k

example (g' : Fundamental.Metric b) (hg' : g'.Kahler) :
    decomposition g u hg k = decomposition g' u hg' k :=
  metric_independent g u hg g' hg' k

include hg in
example (hk : Odd k) : Even (singularBetti X k) := odd_betti_even g hg hk

example [Nonempty X] (hp : p ≤ n) :
    singularComparison g (p+p) (kahlerClass g hg p) ≠ 0 :=
  singular_power_ne_zero g hg hp
