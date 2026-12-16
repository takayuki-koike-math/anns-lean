module

public import Oka.SyzygyNaturality
public import Oka.CechDirectImage

/-! Naturality of homology and of the lift of a representative to cycles. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Canonical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000



open HomologicalComplex

theorem homology_natural {C : Type*} [Category* C] [Abelian C]
    {ι : Type*} {c : ComplexShape ι} {L K : HomologicalComplex C c} (a : L ⟶ K)
    (i j k : ι) (hi : c.prev j = i) (hk : c.next j = k) :
    homologyMap a j ≫ (K.homologyIsoSc' i j k hi hk).hom =
      (L.homologyIsoSc' i j k hi hk).hom ≫
        ShortComplex.homologyMap ((shortComplexFunctor' C c i j k).map a) := by
  subst i k
  rw [homologyIsoSc'_eq_refl,homologyIsoSc'_eq_refl,Iso.refl_hom,Iso.refl_hom,Category.id_comp,
    Category.comp_id]
  rfl

theorem lift_natural {C : Type*} [Category* C] [Abelian C]
    {S T : ShortComplex C} (b : S ⟶ T) {P Q : C}
    {i : P ⟶ S.X₂} {j : Q ⟶ T.X₂} (h : i ≫ S.g = 0) (k : j ≫ T.g = 0)
    (a : P ⟶ Q) (he : i ≫ b.τ₂ = a ≫ j) :
    (S.liftCycles i h ≫ S.homologyπ) ≫ ShortComplex.homologyMap b =
      a ≫ T.liftCycles j k ≫ T.homologyπ := by
  have hw : S.liftCycles i h ≫ ShortComplex.cyclesMap b = a ≫ T.liftCycles j k := by
    rw [← cancel_mono T.iCycles,Category.assoc,ShortComplex.cyclesMap_i,← Category.assoc,
      ShortComplex.liftCycles_i,Category.assoc,ShortComplex.liftCycles_i,he]
  rw [Category.assoc,ShortComplex.homologyπ_naturality,← Category.assoc,hw,Category.assoc]

end Oka.Grauert.Canonical
