module

public import ANNS.ChapterI.CoordinateMetric

/-! # I.8.5. The unique right inverse orthogonal to the kernel -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
open Set Function TopologicalSpace Filter Topology
open scoped ContDiff Manifold

namespace ANNS.OrthogonalSplitting

open Bundle
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 65536


variable {F G : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]

def Positive (g : F →L[ℝ] F →L[ℝ] ℝ) : Prop :=
  (∀ u v,g u v=g v u) ∧ ∀ v,v≠0 → 0<g v v

abbrev Dual (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F] := F →L[ℝ] ℝ
abbrev Form (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F] := F →L[ℝ] Dual F

variable [FiniteDimensional ℝ F] [FiniteDimensional ℝ G]
    {g : Form F} {b : F →L[ℝ] G}

theorem Positive.invertible (hg : Positive g) : g.IsInvertible := by
  let m : NormalGeometry.MetricData F := {
    domain := univ
    isOpen := isOpen_univ
    g := fun _ ↦ g
    smooth := contDiffOn_const
    symmetric := fun _ _ ↦ hg.1
    positive := fun _ _ ↦ hg.2 }
  exact NormalGeometry.MetricData.metric_invertible (m:=m) (x:=0) (mem_univ _)

def transpose : (F →L[ℝ] G) →L[ℝ] Dual G →L[ℝ] Dual F :=
  (ContinuousLinearMap.compL ℝ F G ℝ).flip

def adj (g : Form F) (b : F →L[ℝ] G) : Dual G →L[ℝ] F := g.inverse.comp (transpose b)

def gram (g : Form F) (b : F →L[ℝ] G) : Dual G →L[ℝ] G := b.comp (adj g b)

def sectionMap (g : Form F) (b : F →L[ℝ] G) : G →L[ℝ] F :=
  (adj g b).comp (gram g b).inverse

omit [FiniteDimensional ℝ G] in
theorem adj_pair (hg : Positive g) (b : F →L[ℝ] G) (l : Dual G) (v : F) :
    g (adj g b l) v=l (b v) := by
  have he := congrArg (fun L : Dual F →L[ℝ] Dual F ↦ L (transpose b l) v)
    hg.invertible.self_comp_inverse
  exact he

theorem gram_invertible (hg : Positive g) (hb : Surjective b) : (gram g b).IsInvertible := by
  have hi : Injective (gram g b).toLinearMap := by
    rw [← LinearMap.ker_eq_bot]
    apply LinearMap.ker_eq_bot'.mpr
    intro l hl
    change b (adj g b l)=0 at hl
    have hz : adj g b l=0 := by
      by_contra hn
      have hp := hg.2 _ hn
      rw [adj_pair hg,hl,map_zero] at hp
      exact (lt_irrefl (0:ℝ)) hp
    apply ContinuousLinearMap.ext
    intro w
    obtain ⟨v,rfl⟩ := hb w
    rw [← adj_pair hg,hz,map_zero,zero_apply,zero_apply]
  let e : Dual G ≃ₗ[ℝ] Module.Dual ℝ G := LinearMap.toContinuousLinearMap.symm
  have hr : Module.finrank ℝ (Dual G)=Module.finrank ℝ G := e.finrank_eq.trans Subspace.dual_finrank_eq
  have hbi : Bijective (gram g b).toLinearMap :=
    ⟨hi,(LinearMap.injective_iff_surjective_of_finrank_eq_finrank hr).mp hi⟩
  exact ⟨(LinearEquiv.ofBijective _ hbi).toContinuousLinearEquiv,rfl⟩

theorem right_inverse (hg : Positive g) (hb : Surjective b) (w : G) :
    b (sectionMap g b w)=w := by
  have hw := congrArg (fun L : G →L[ℝ] G ↦ L w) (gram_invertible hg hb).self_comp_inverse
  exact hw

omit [FiniteDimensional ℝ G] in
theorem orthogonal (hg : Positive g) {v : F} (hv : b v=0) (w : G) :
    g (sectionMap g b w) v=0 := by
  rw [sectionMap,ContinuousLinearMap.comp_apply,adj_pair hg,hv,map_zero]

end ANNS.OrthogonalSplitting
