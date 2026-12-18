module

public import Oka.FibreDimensionFinite
public import Oka.AnalyticSpacePointIdeal

/-! The generator number of the direct image of an injective finite map is the length of its full analytic fibre. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.AnalyticSpace.FibreDimension
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf AnalyticSpace StalkRing RegularSequence
variable {X Y Z : AnalyticSpace} {I J : Type} [Fintype I] [Fintype J]
variable {W : AnalyticSpace} {x : X} {y : Y} {z : Z} {w : W}
variable {k n d m : ℕ} {P Q : ClosedIdeal X} {f : X ⟶ Y}

open ComplexStalk StalkModule LocalRank

theorem fibre_ideal (f : X ⟶ Y) (x : X) :
    (closedFibre f (f.base x)).ideal x = (maximal Y.T (f.base x)).map (f.stalkMap x) := by
  change ((pointIdeal _).ideal (f.base x)).map (f.stalkMap x) = _
  rw [pointIdeal_here]

theorem evaluation_zero (e : FiniteOver f.base) (i : Function.Injective f.base) (x : X)
    (v : directAt f x) :
    project Y.T Y.scalars (ProperImage.directStructure f) (f.base x) v = 0 ↔
      evaluation f x v ∈ (closedFibre f (f.base x)).ideal x := by
  let _ := (f.stalkMap x).toAlgebra
  let _ := structureAt Y.scalars (ProperImage.directStructure f) (f.base x)
  have b := evaluation_bijective e i x
  let I := maximal Y.T (f.base x)
  let T : Submodule (Y.LocalRing (f.base x)) (directAt f x) := ⊤
  have r : T.map (evaluation f x) = ⊤ := by
    apply top_unique
    intro z _
    obtain ⟨t,rfl⟩ := b.surjective z
    exact ⟨t,Submodule.mem_top,rfl⟩
  have l := Submodule.map_smul'' I T (evaluation f x)
  rw [r,Ideal.smul_top_eq_map] at l
  refine (project_zero Y.T Y.scalars _ _ v).trans ?_
  rw [fibre_ideal]
  change v ∈ I • T ↔ evaluation f x v ∈
    (I.map (algebraMap (Y.LocalRing (f.base x)) (X.LocalRing x))).restrictScalars
      (Y.LocalRing (f.base x))
  rw [← l]
  refine ⟨fun h => ⟨v,h,rfl⟩,?_⟩
  rintro ⟨z,h,k⟩
  exact b.injective k ▸ h

theorem finite_length (h : IsProperMap f.base) (e : FiniteOver f.base)
    (i : Function.Injective f.base) (x : X) :
    Colength (X.scalarAt x) ((closedFibre f (f.base x)).ideal x)
      (Forster.number (ProperImage.directStructure f) (f.base x)) := by
  let _ := (X.scalarAt x).toAlgebra
  let N := ProperImage.directStructure f
  let J := (closedFibre f (f.base x)).ideal x
  let p := project Y.T Y.scalars N (f.base x)
  let q := (Ideal.Quotient.mkₐ ℂ J).toLinearMap.comp (linearEvaluation f x)
  have r (z : directAt f x) : p z = 0 ↔ q z = 0 :=
    (evaluation_zero e i x z).trans (Ideal.Quotient.eq_zero_iff_mem.symm)
  have l : Function.Surjective q :=
    Ideal.Quotient.mk_surjective.comp (evaluation_bijective e i x).surjective
  obtain ⟨w⟩ := equiv_quotients p q (Submodule.mkQ_surjective _) l r
  let _ := Forster.fibre_finite (ProperImage.coherent f h) (f.base x)
  exact ⟨Module.Finite.of_surjective w.toLinearMap w.surjective,w.finrank_eq.symm⟩
end Oka.Grauert.AnalyticSpace.FibreDimension
