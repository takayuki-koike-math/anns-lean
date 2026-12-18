module

public import Oka.HyperDerivedPush
public import Oka.HyperBounds

/-! The bounded coherent derived functor and its compatibility with the bounded-below version under a uniform fibre dimension bound. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite CategoryTheory.Limits Oka.Transfer Oka.AnalyticSheaf Oka.Stein Oka.Grauert Oka.Grauert.Hyper Oka Oka.Grauert.Ringed
open scoped Classical
namespace Oka.Grauert.Ringed.IsComplexSpace
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 158000
universe w w'
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {R : TopCat.Sheaf RingCat.{0} (TopCat.of X)}
variable {S : TopCat.Sheaf RingCat.{0} (TopCat.of Y)}
variable {d : ℂ →+* Coeff R ⊤} {c : ℂ →+* Coeff S ⊤}
variable {f : TopCat.of X ⟶ TopCat.of Y} {σ : Arrow R S f}
variable (a : IsComplexSpace R d) (b : IsComplexSpace S c) (m : ComplexMap σ d c)
variable [HasDerivedCategory.{w} (SheafOfModules.{0} R)]
variable [HasDerivedCategory.{w'} (SheafOfModules.{0} S)]
variable [T2Space X] (p : IsProperMap f) {r : ℕ} (h : ∀ x, a.relativeDim b (σ := σ) x ≤ r)

include a b m p h in
theorem bounded_closed (L : DerivedCategory.Plus (SheafOfModules.{0} R))
    (t : a.stable_coherent.bounded L) :
    b.stable_coherent.bounded ((direct σ).rightDerivedFunctorPlus.obj L) := by
  obtain ⟨e,u,k⟩ := (a.stable_coherent.bounded_iff L).mp t
  exact ⟨a.plus_closed b m p L e,u+r,a.hyper_bound b m L p u e h⟩

abbrev boundedPush : a.DBounded ⥤ b.DBounded :=
  restrictFunctor a.stable_coherent.bounded b.stable_coherent.bounded
    (direct σ).rightDerivedFunctorPlus (a.bounded_closed b m p h)

theorem boundedPush_tri : (a.boundedPush b m p h).IsTriangulated :=
  inferInstance

def boundedPushIso :
    a.boundedPush b m p h ⋙ b.stable_coherent.bounded.ι ≅
      a.stable_coherent.bounded.ι ⋙ (direct σ).rightDerivedFunctorPlus :=
  restrictionIso _ _ _ (a.bounded_closed b m p h)

def boundedToPlus :
    a.boundedPush b m p h ⋙ b.stable_coherent.inclusion ≅
      a.stable_coherent.inclusion ⋙ a.derivedPush b m p :=
  Iso.refl _

theorem bounded_interval (L : a.DBounded) (l u : ℤ) [L.obj.IsGE l] [L.obj.IsLE u] :
    ((a.boundedPush b m p h).obj L).obj.IsGE l ∧
    ((a.boundedPush b m p h).obj L).obj.IsLE (u+r) :=
  ⟨lower_bound (direct σ) L.obj l,a.hyper_bound b m L.obj p u L.property.1 h⟩
end Oka.Grauert.Ringed.IsComplexSpace
