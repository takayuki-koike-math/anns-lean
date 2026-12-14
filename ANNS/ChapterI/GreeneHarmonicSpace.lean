module

public import ANNS.ChapterI.GreeneL2Estimate

/-! # Weak harmonic subspaces as orthogonal complements of actual Laplacians
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 200000
open Set Function Filter Topology Bundle TopologicalSpace MeasureTheory
open scoped ContDiff Manifold

namespace ANNS.GreeneWu
open EllipticLocal CoordinatePDE

namespace Beltrami
open RiemannianDensity ChartTangentMaps SmoothBundle.CoordinateCover IsManifold
open scoped Bundle
variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (Chart n) M]
    [IsManifold 𝓘(ℝ,Chart n) ∞ M]
variable {a p : M} {U K : Set M} {f g : M → ℝ} {y : Chart n}


variable (n) in
def tests (U : Set M) : Submodule ℝ (M → ℝ) where
  carrier := {f | Test n U f}
  zero_mem' := ⟨contMDiff_const,HasCompactSupport.zero,by simp⟩
  add_mem' := fun {_ _} hf hg ↦ Test.add hf hg
  smul_mem' := fun r _ hf ↦ Test.smul hf r

variable [RiemannianBundle (fun p : M ↦ TangentSpace 𝓘(ℝ,Chart n) p)]
variable [IsContMDiffRiemannianBundle 𝓘(ℝ,Chart n) ∞ (Chart n) (fun p : M ↦ TangentSpace 𝓘(ℝ,Chart n) p)]

variable [MeasurableSpace M] {μ : Measure M}

variable (n μ) in
def inclusion (U : Set M) : tests n U →ₗ[ℝ] Lp ℝ 2 μ :=
  (ltwo μ).comp (tests n U).subtype

variable (n μ) in
def applyLap (U : Set M) : tests n U →ₗ[ℝ] Lp ℝ 2 μ where
  toFun f := ltwo μ (lap n f.val)
  map_add' f g := by
    have hf : Test n U f.val := f.property
    have hg : Test n U g.val := g.property
    change ltwo μ (lap n (f.val + g.val)) = _
    rw [lap_add hf.smooth hg.smooth,map_add]
  map_smul' r f := by
    have hf : Test n U f.val := f.property
    change ltwo μ (lap n (r • f.val)) = _
    rw [lap_smul _ hf.smooth,map_smul]
    rfl

variable (n μ) in
def solutions (U : Set M) : Submodule ℝ (Lp ℝ 2 μ) := (applyLap n μ U).rangeᗮ

open scoped RealInnerProductSpace
variable {V D : Set M} {z u : Lp ℝ 2 μ}

theorem solutions_iff : u ∈ solutions n μ U ↔ Weak n U (charge μ u) := by
  rw [solutions,Submodule.mem_orthogonal']
  constructor
  · exact fun h f hf ↦ h _ ⟨⟨f,hf⟩,rfl⟩
  · rintro h _ ⟨f,rfl⟩
    exact h _ f.property

theorem solutions_closed (U : Set M) : IsClosed (solutions n μ U : Set (Lp ℝ 2 μ)) :=
  (applyLap n μ U).range.isClosed_orthogonal

theorem solutions_mono (hs : V ⊆ U) : solutions n μ U ≤ solutions n μ V := by
  intro z hz
  rw [solutions_iff] at hz ⊢
  exact fun g hg ↦ hz g (hg.mono hs)


end Beltrami

end ANNS.GreeneWu
