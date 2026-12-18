module

public import Oka.FlatRowMatrix

/-! Exactness of a row in coordinates after applying an additive functor. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Perfect
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf Stein.Thickening SiteSections ComplexStalk StalkRing StalkModule Cartan Cech Parameter Adic RegularSequence
variable {X : Type} [TopologicalSpace X]
variable {R : TopCat.Sheaf RingCat.{0} (TopCat.of X)}
variable {M N L : SheafOfModules.{0} R} {n m : ℕ}

variable (V : Values R)

theorem Values.exact_iff (a : Fin m → Fin n → (M ⟶ N)) (b : Fin n → (N ⟶ L)) :
    Function.Exact (V.map (matrixMap a)) (V.map (sumMap b)) ↔
    ∀ x : Fin n → V.space N, (∑ i, V.map (b i) (x i) = 0) ↔
      ∃ y : Fin m → V.space M, ∀ i, x i = ∑ j, V.map (a j i) (y j) := by
  have t (z : V.space (copies N n)) :
      z ∈ Set.range (V.map (matrixMap a)) ↔
        ∃ y : Fin m → V.space M, ∀ i,
          V.map (takeAt N i) z = ∑ j, V.map (a j i) (y j) := by
    constructor
    · rintro ⟨x,rfl⟩
      exact ⟨fun j => V.map (takeAt M j) x,V.apply_matrix a x⟩
    · rintro ⟨y,hy⟩
      refine ⟨V.pack y,V.ext fun i => ?_⟩
      rw [V.apply_matrix,hy]
      simp only [V.unpack]
  constructor
  · intro h x
    have e := h (V.pack x)
    rw [V.apply_sum,t] at e
    simpa only [V.unpack] using e
  · intro h z
    rw [t,V.apply_sum]
    exact h _
end Oka.Grauert.Perfect
