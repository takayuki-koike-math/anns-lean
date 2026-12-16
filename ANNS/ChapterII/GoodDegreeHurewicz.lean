module

public import ANNS.ChapterII.GoodDegreePairing
public import ANNS.ChapterI.MonoDegreeOne

/-! # ANNS II.3.85. The Hurewicz and universal-coefficient character of I.7.32 -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Simplicial

namespace ANNS.ChapterII.OrderedCech.TopologicalComparison.DegreeOne

open Comparison ANNS.Integral ANNS.SmallSingular
open ANNS.Integral.SmallSingular



variable {X : TopCat.{0}} {ι : Type} {U : ι → Opens X}
    {G : Type} [AddCommGroup G]

open ANNS.AlgebraicTopology unitInterval ANNS.CousinData.Flat

local instance cyclesInt (K : ChainComplex (ModuleCat ℤ) ℕ)
    (i j k : ℕ) : Module ℤ (K.sc' i j k).g.hom.ker := (K.sc' i j k).g.hom.ker.module

theorem eval_representatives (K : ChainComplex (ModuleCat ℤ) ℕ)
    (i j k : ℕ) (hi : (ComplexShape.down ℕ).prev j = i) (hk : (ComplexShape.down ℕ).next j = k)
    (z : K.homology j) (x : (K.sc' i j k).g.hom.ker)
    (hz : (ANNS.ModuleHomologyRepresentatives.quotientIso K i j k hi hk
      (K.sc' i j k) (Iso.refl _)).hom z = Submodule.Quotient.mk x)
    (f : (ANNS.DualHomology.precomp (M := G) (K.sc j).f.hom).ker) :
    ANNS.ChainCohomology.evaluation K G j (Submodule.Quotient.mk f) z = f.val x.val := by
  subst i k
  let S := K.sc j
  have e : (ANNS.ModuleHomologyRepresentatives.quotientIso K _ j _ rfl rfl
      (K.sc' _ j _) (Iso.refl _)).hom = S.moduleCatHomologyIso.hom := by
    change ShortComplex.homologyMap (𝟙 S) ≫ ShortComplex.homologyMap (𝟙 S) ≫
      S.moduleCatHomologyIso.hom = S.moduleCatHomologyIso.hom
    rw [ShortComplex.homologyMap_id,Category.id_comp,Category.id_comp]
  rw [e] at hz
  change ANNS.DualHomology.iota (M := G) S.f.hom S.g.hom
    (ANNS.ChainCohomology.boundary_comp K j) (Submodule.Quotient.mk f)
    (S.moduleCatHomologyIso.hom z) = _
  exact congrArg (ANNS.DualHomology.iota (M := G) S.f.hom S.g.hom
    (ANNS.ChainCohomology.boundary_comp K j) (Submodule.Quotient.mk f)) hz

theorem eval_loop {x : X} (p : Path x x) (z : SingularCohomology X G 1) :
    evalSingular X G 1 z (Hurewicz.map x (loopClass p)).toAdd = loopValue p G z := by
  obtain ⟨a,rfl⟩ := representative z
  let K := integralSingularComplex X
  let f := (ANNS.Integral.SimplicialCochains.functionEquiv (singular X) G 1).symm a.val
  have hf : f ∈ (ANNS.DualHomology.precomp (M := G) (K.sc 1).f.hom).ker := by
    apply (ANNS.Integral.ChainCohomology.mem_dualCycles_iff K G 1 f).mpr
    apply (ANNS.Integral.SimplicialCochains.functionEquiv (singular X) G 2).injective
    change ANNS.Integral.SimplicialCochains.functionEquiv (singular X) G 2
      (ANNS.Integral.SimplicialCochains.integralDifferential (singular X) G 1
        ((ANNS.Integral.SimplicialCochains.functionEquiv (singular X) G 1).symm a.val)) = _
    rw [ANNS.Integral.SimplicialCochains.functionEquiv_differential,
      LinearEquiv.apply_symm_apply,map_zero]
    exact a.property
  rw [loopValue_class]
  exact (eval_representatives K 2 1 0 (by simp) (by simp)
    (Hurewicz.map x (loopClass p)).toAdd (Hurewicz.loopCycle p) (Hurewicz.map_loop p)
    (G := G) ⟨f,hf⟩).trans
      (ANNS.Integral.SimplicialCochains.functionEquiv_symm_generator (singular X) G 1 a.val (pathSimplex p))

theorem character_loop [PathConnectedSpace X] {A : Type} [CommGroup A]
    {x : X} (p : Path x x) (z : SingularCohomology X (Additive A) 1) :
    (characterCohomology x A).symm z (loopClass p) = (loopValue p (Additive A) z).toMul :=
  congrArg Additive.toMul (eval_loop p z)

end ANNS.ChapterII.OrderedCech.TopologicalComparison.DegreeOne
