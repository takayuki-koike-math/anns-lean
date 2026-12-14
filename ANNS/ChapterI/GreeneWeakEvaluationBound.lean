module

public import ANNS.ChapterI.GreeneChargeSupport

/-! # Interior point evaluations are uniformly bounded on compact sets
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
variable [RiemannianBundle (fun p : M ↦ TangentSpace 𝓘(ℝ,Chart n) p)]
variable [IsContMDiffRiemannianBundle 𝓘(ℝ,Chart n) ∞ (Chart n) (fun p : M ↦ TangentSpace 𝓘(ℝ,Chart n) p)]
variable [SigmaCompactSpace M] [T2Space M]
    [IsContinuousRiemannianBundle (Chart n) (fun p : M ↦ TangentSpace 𝓘(ℝ,Chart n) p)]
variable [MeasurableSpace M] [BorelSpace M] {μ : Measure M}


open scoped RealInnerProductSpace
variable {V D : Set M} {z u : Lp ℝ 2 μ}

variable [FirstCountableTopology M]

theorem interior_bound (hμ : IsRiemannianVolume n μ) (ho : IsOpen U)
    (hk : IsCompact K) (hs : K ⊆ U) :
    ∃ C : ℝ,0 < C ∧ ∀ u ∈ solutions n μ U,∀ f : M → ℝ,ContinuousOn f U →
      (∀ g,Test n U g → charge μ u g = ∫ p,f p * g p ∂μ) → ∀ x ∈ K,|f x| ≤ C * ‖u‖ := by
  let := hμ.locallyFinite
  let := hμ.openPos
  let H := solutions n μ U
  let : CompleteSpace H := (solutions_closed _).completeSpace_coe
  choose w hw he using fun z : H ↦ solution_rep hμ ho z.property
  have heval (x : K) : ∃ T : H →L[ℝ] ℝ,∀ z,T z = w z x := by
    have hx := hs x.property
    apply eval_of_integrals μ w x (fun z ↦
      (hw z).1.continuousOn.continuousAt (ho.mem_nhds hx))
    intro A hA
    obtain ⟨W,hs',hw',hx'⟩ := mem_nhds_iff.mp (inter_mem hA (ho.mem_nhds hx))
    obtain ⟨b,hb,h1,h2⟩ := cutoff n isCompact_singleton hw' (singleton_subset_iff.mpr hx')
    have hp (y) := (h2 y).1
    have hi := hb.smooth.continuous.integral_pos_of_hasCompactSupport_nonneg_ne_zero
      (μ := μ) (x := x.val) hb.compact hp ((h1 _ (mem_singleton _)).eq_of_nhds.trans_ne one_ne_zero)
    have ht := hb.mono (hs'.trans inter_subset_right)
    let L := (innerSL ℝ (ltwo μ b)).comp H.subtypeL
    refine ⟨b,hb.smooth.continuous.integrable_of_hasCompactSupport hb.compact,hp,hi,
      (subset_tsupport b).trans (hb.support.trans (hs'.trans inter_subset_left)),
      fun z ↦ ht.integrable_mul ho (hw z).1.continuousOn,L,fun z ↦ ?_⟩
    change inner ℝ (ltwo μ b) z.val = _
    rw [real_inner_comm]
    exact he z b ht
  choose T hT using heval
  obtain ⟨C,hC⟩ := banach_steinhaus (g := T) (fun z ↦ by
    obtain ⟨r,hr⟩ := hk.exists_bound_of_continuousOn ((hw z).1.continuousOn.mono hs)
    exact ⟨r,fun x ↦ by rw [hT]; exact hr _ x.property⟩)
  refine ⟨|C|+1,by positivity,fun u hu f hf hrep x hx ↦ ?_⟩
  let z : H := ⟨u,hu⟩
  have hh : EqOn f (w z) U :=
    eq_of_tests ho hf (hw z).1.continuousOn (μ := μ) (n := n)
      (fun b hb ↦ (hrep b hb).symm.trans (he z b hb))
  have ht := (T ⟨x,hx⟩).le_opNorm z
  rw [hT,Real.norm_eq_abs] at ht
  rw [hh (hs hx)]
  exact ht.trans (mul_le_mul_of_nonneg_right ((hC _).trans
    ((le_abs_self _).trans (le_add_of_nonneg_right zero_le_one))) (norm_nonneg z))


end Beltrami

end ANNS.GreeneWu
