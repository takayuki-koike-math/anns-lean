module

public import ANNS.ChapterI.NormalSubspace
public import Mathlib.LinearAlgebra.Projection

/-! # I.8.4. Canonical orthogonal representative of each class modulo the tangent image. -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
open Set Function TopologicalSpace Filter Topology
open scoped ContDiff Manifold

namespace ANNS.NormalTube

open Bundle NormalGeometry
set_option synthInstance.maxHeartbeats 500000
set_option synthInstance.maxSize 65536
variable {F E : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
variable [FiniteDimensional ℝ F] [FiniteDimensional ℝ E]
    {Y M : Type*} [TopologicalSpace Y] [ChartedSpace F Y] [IsManifold 𝓘(ℝ,F) ∞ Y]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]

local notation "JY" => 𝓘(ℝ,F)
local notation "JM" => 𝓘(ℝ,E)
local notation "JT" => (ModelWithCorners.prod 𝓘(ℝ,E) 𝓘(ℝ,E))
local notation "TM" => TangentBundle 𝓘(ℝ,E) M
local notation "TC" => chartAt (ModelProd E E)

variable (g : NativeMetric E M) {i : Y → M}
    (hi : Manifold.IsSmoothEmbedding 𝓘(ℝ,F) 𝓘(ℝ,E) ∞ i) (p : Y)

section Linear
variable {V : Type*} [AddCommGroup V] [Module ℝ V] [TopologicalSpace V]
    (B : V →L[ℝ] V →L[ℝ] ℝ) (S : Submodule ℝ V)

def test : V →ₗ[ℝ] Module.Dual ℝ S where
  toFun v := (B v).toLinearMap.comp S.subtype
  map_add' x y := LinearMap.ext fun u ↦ by simp
  map_smul' c x := LinearMap.ext fun u ↦ by simp

theorem complement [FiniteDimensional ℝ V] (hp : ∀ v : V, v ≠ 0 → 0 < B v v) :
    IsCompl S (test B S).ker := by
  have hd : Disjoint S (test B S).ker := by
    apply Submodule.disjoint_def.mpr
    intro v hv h
    by_contra hn
    exact (hp v hn).ne' (congrArg (fun l : Module.Dual ℝ S ↦ l ⟨v,hv⟩) (LinearMap.mem_ker.mp h))
  refine ⟨hd,?_⟩
  let A := (test B S).comp S.subtype
  have ha : Injective A := by
    apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    intro u hu
    exact Subtype.ext (Submodule.disjoint_def.mp hd u.val u.property (LinearMap.mem_ker.mpr hu))
  have hs := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    Subspace.dual_finrank_eq.symm).mp ha
  rw [codisjoint_iff_le_sup]
  intro v _
  obtain ⟨w,hw⟩ := hs (test B S v)
  refine Submodule.mem_sup.mpr ⟨w,w.property,v-w.val,LinearMap.mem_ker.mpr ?_,add_sub_cancel _ _⟩
  rw [map_sub,sub_eq_zero]
  exact hw.symm

end Linear

def tangentImage (F E : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [ChartedSpace E M] [ChartedSpace F Y]
    (i : Y → M) (y : Y) : Submodule ℝ (TangentSpace 𝓘(ℝ,E) (i y)) :=
  LinearMap.range (mfderiv 𝓘(ℝ,F) 𝓘(ℝ,E) i y).toLinearMap

def perpendicular (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F] [ChartedSpace F Y]
    (i : Y → M) (y : Y) := (test (g.inner (i y)) (tangentImage F E i y)).ker

def representative (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F] [ChartedSpace F Y]
    (i : Y → M) (y : Y) :
    (TangentSpace JM (i y) ⧸ tangentImage F E i y) ≃ₗ[ℝ] ↥(perpendicular g F i y) :=
  Submodule.quotientEquivOfIsCompl _ _ (complement _ _ (g.pos _))

omit [FiniteDimensional ℝ F] [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ,F) ∞ Y]
    in
theorem mem_perpendicular (y : Y) (v : TangentSpace JM (i y)) :
    v ∈ perpendicular g F i y ↔ ∀ u, g.inner (i y) v (mfderiv JY JM i y u)=0 := by
  constructor
  · intro h u
    exact congrArg (fun l : Module.Dual ℝ (tangentImage F E i y) ↦ l ⟨_,u,rfl⟩)
      (LinearMap.mem_ker.mp h)
  intro h
  apply LinearMap.mem_ker.mpr
  apply LinearMap.ext
  rintro ⟨_,u,rfl⟩
  exact h u

end ANNS.NormalTube
