module

public import ANNS.ChapterI.GreeneTangent
public import ANNS.ChapterI.GreeneImmersion

/-! # Chart criteria for separation of points and tangent vectors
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
open Module

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {M : Type*} [TopologicalSpace M] {H : Submodule ℝ C(M,ℝ)} {k : ℕ}
variable [FiniteDimensional ℝ E] {S : Set H}
variable [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]

/-- The scalar interpolation conditions in Greene–Wu, §2. -/
structure Separates (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    {M : Type*} [TopologicalSpace M] [ChartedSpace E M] (H : Submodule ℝ C(M,ℝ)) : Prop where
  smooth (f : H) : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,ℝ) ∞ f.val
  point (x y : M) : x ≠ y → ∃ f : H,f.val x ≠ f.val y
  tangent (a : M) (x : E) : x ∈ (chartAt E a).target → ∀ v : E,v ≠ 0 →
    ∃ f : H,fderiv ℝ (f.val ∘ (chartAt E a).symm) x v ≠ 0

def realize (f : Fin k → H) (x : M) : Fin k → ℝ := fun i ↦ (f i).val x

omit [FiniteDimensional ℝ E] in
theorem chart_smooth (h : Separates E H) (a : M) (f : H) :
    ContDiffOn ℝ ∞ (f.val ∘ (chartAt E a).symm) (chartAt E a).target :=
  contMDiffOn_iff_contDiffOn.mp ((h.smooth f).comp_contMDiffOn contMDiffOn_chart_symm)

theorem generic_ne [BaireSpace H] (h : Separates E H) (hs : Detects S)
    (hk : 2*finrank ℝ E < k) (a : Fin k → H) (u v : M) :
    ∀ᶠ p in residual (Box (ev H) S k),∀ x ∈ (chartAt E u).source,
      ∀ y ∈ (chartAt E v).source,x ≠ y → realize (a+p.val) x ≠ realize (a+p.val) y := by
  let e := chartAt E u
  let e' := chartAt E v
  filter_upwards [generic_pair hs hk a e.open_target e'.open_target e.symm e'.symm
    (chart_smooth h u) (chart_smooth h v)] with p hp
  intro x hx y hy he he'
  have ht := hp (e x) (e.map_source hx) (e' y) (e'.map_source hy)
  rw [e.left_inv hx,e'.left_inv hy] at ht
  obtain ⟨i,hi⟩ := ht (h.point x y he)
  exact hi (congrFun he' i)

theorem generic_immersion_at [BaireSpace H] (h : Separates E H) (hs : Detects S)
    (hk : 2*finrank ℝ E < k) (a : Fin k → H) (u : M) :
    ∀ᶠ p in residual (Box (ev H) S k),∀ x ∈ (chartAt E u).source,
      Manifold.IsImmersionAtOfComplement (Extra E (Fin k → ℝ)) 𝓘(ℝ,E) 𝓘(ℝ,Fin k → ℝ) ∞
        (realize (a+p.val)) x := by
  let e := chartAt E u
  filter_upwards [generic_tangent hs hk a e.open_target e.symm (chart_smooth h u)] with p hp
  intro x hx
  let F := realize (a+p.val) ∘ e.symm
  have hf : ContDiffOn ℝ ∞ F e.target :=
    contDiffOn_pi.mpr fun i ↦ chart_smooth h u ((a+p.val) i)
  apply immersion_at _ u hf hx
  have hx' := e.map_source hx
  have hd := (hf.contDiffAt (e.open_target.mem_nhds hx')).differentiableAt (by simp)
  intro v w he
  by_contra hv
  obtain ⟨i,hi⟩ := hp _ hx' (v-w) (h.tangent u _ hx' _ (sub_ne_zero.mpr hv))
  apply hi
  change fderiv ℝ (fun z ↦ F z i) (e x) (v-w) = 0
  rw [fderiv_apply hd,ContinuousLinearMap.comp_apply,map_sub,he,sub_self,map_zero]

end ANNS.GreeneWu
