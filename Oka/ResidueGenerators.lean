module

public import Oka.ResidueSpace

/-! A tuple generates the finite analytic stalk exactly when it generates the residue vector space. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.LocalRank
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Stein Transfer AnalyticSheaf ComplexStalk StalkRing
variable {Y : Type} [TopologicalSpace Y] {B : Functions Y}
variable {S : TopCat.Sheaf RingCat.{0} (TopCat.of Y)}
variable {U V W : Opens Y}
variable (D : Thickening S B)
variable {c : ℂ →+* Coeff S ⊤} {M N : SheafOfModules.{0} S} {p : Y}
open StalkModule Stein.Thickening
variable (c) (M) (p)
variable {I J : Type} [Fintype I] [Fintype J]
variable (b : Atlas B) (hc : (D.map ⊤).comp c = b.scalars)


abbrev columns (v : I → G c M p) := Fintype.linearCombination ℂ (project D c M p ∘ v)

abbrev generates (v : I → G c M p) : Prop :=
  let _ := structureAt c M p
  Submodule.span (stalk S p) (Set.range v) = ⊤

include hc in
theorem columns_surjective (v : I → G c M p) (hv : generates c M p v) :
    Function.Surjective (columns D c M p v) := by
  let _ := StalkRing.ring D p
  let _ := structureAt c M p
  intro y
  obtain ⟨x,rfl⟩ := Submodule.Quotient.mk_surjective _ y
  have h : Function.Surjective (Fintype.linearCombination (stalk S p) v) := by
    rw [← LinearMap.range_eq_top,Fintype.range_linearCombination]
    exact hv
  obtain ⟨w,rfl⟩ := h x
  exact ⟨_,(project_combination D c M p b hc v w).symm⟩

include hc in
theorem finite (hM : M.IsFiniteType) : FiniteDimensional ℂ (space D c M p) := by
  obtain ⟨I,fI,v,hv⟩ := StalkModule.generated c M p hM
  exact Module.Finite.of_surjective _ (columns_surjective D c M p b hc v hv)

include b in
theorem generate_of_columns (v : I → G c M p) (hM : M.IsFiniteType)
    (he : Function.Surjective (columns D c M p v)) : generates c M p v := by
  let _ := StalkRing.ring D p
  let _ := structureAt c M p
  apply StalkModule.generators c M p D b hM _ (maximal D p) le_rfl
  intro x _
  obtain ⟨w,hw⟩ := he (project D c M p x)
  let z := fun i => StalkModule.constants c p (w i)
  let y := Fintype.linearCombination (stalk S p) v z
  have hy : y ∈ Submodule.span (stalk S p) (Set.range v) := by
    rw [← Fintype.range_linearCombination]
    exact ⟨z,rfl⟩
  have e : project D c M p y = project D c M p x := by
    refine Eq.trans ?_ hw
    rw [columns,Fintype.linearCombination_apply]
    unfold y
    rw [Fintype.linearCombination_apply,map_sum]
    exact Finset.sum_congr rfl fun i _ =>
      (congrArg (project D c M p) (constant_action c M p (w i) (v i))).trans
        (map_smul _ _ _)
  exact Submodule.mem_sup.mpr ⟨y,hy,x-y,(project_zero D c M p _).mp
    (by rw [map_sub,e,sub_self]),add_sub_cancel _ _⟩

include hc

theorem generates_iff (v : I → G c M p) (hM : M.IsFiniteType) :
    generates c M p v ↔ Function.Surjective (columns D c M p v) :=
  ⟨columns_surjective D c M p b hc v,generate_of_columns D c M p b v hM⟩

theorem size_le (v : I → G c M p) (hv : generates c M p v) :
    size D c M p ≤ Fintype.card I := by
  simpa only [size,Module.finrank_pi] using LinearMap.finrank_le_finrank_of_surjective
    (columns_surjective D c M p b hc v hv)

end Oka.Grauert.LocalRank
