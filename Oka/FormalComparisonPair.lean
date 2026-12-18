module

public import Oka.FormalComparisonQuotient
public import Oka.DerivedNaturality

/-! Naturality for a commutative square and exactness at the middle of any pair of morphisms of coherent sheaves after completing their stalks. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.FormalComparison
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf Cartan ComplexStalk StalkRing StalkModule
variable {Y : Type} [TopologicalSpace Y] {B : Functions Y}
variable {S : TopCat.Sheaf RingCat.{0} (TopCat.of Y)}
variable (D : Thickening S B) (c : ℂ →+* Coeff S ⊤) (p : Y) (I : Ideal (stalk S p))
variable {K L J : SheafOfModules.{0} S} (e : K ⟶ L) (d : L ⟶ J)

theorem composition (x : complete c K p D I) :
    completed D c p I (e ≫ d) x = completed D c p I d (completed D c p I e x) := by
  apply FormalComparison.ext D c p I
  intro n
  obtain ⟨v,hv⟩ := represents D c p I (z := x) n
  refine ⟨_,map_rep D c p I (e ≫ d) hv,?_⟩
  rw [ComplexStalk.comp]
  exact map_rep D c p I d (map_rep D c p I e hv)

theorem square {K' : SheafOfModules.{0} S}
    {a : K ⟶ K'} {b : K' ⟶ J} (h : e ≫ d = a ≫ b) (x : complete c K p D I) :
    completed D c p I d (completed D c p I e x) = completed D c p I b (completed D c p I a x) := by
  rw [← composition,← composition,h]

theorem pair (b : Atlas B) (h : Horseshoe.ExactPair e d) (hl : L.IsFiniteType)
    (hj : J.IsFiniteType) :
    Function.Exact (completed D c p I e) (completed D c p I d) := by
  let _ := StalkRing.ring D p
  let _ := structureAt c K p
  let _ := structureAt c L p
  let _ := structureAt c J p
  have := StalkRing.noetherian D b p
  have := StalkModule.finite c L p hl
  have := StalkModule.finite c J p hj
  exact middle I (linear c p e) (linear c p d) (ComplexStalk.exact c p h.exact)
end Oka.Grauert.FormalComparison
