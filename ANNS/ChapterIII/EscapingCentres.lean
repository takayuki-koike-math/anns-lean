module

public import ANNS.ChapterIII.DiscContinuity

public import ANNS.ChapterIII.AxisCylinder
public import ANNS.ChapterIII.BoundaryPole

/-! # ANNS III.2.148. Uniform maximum modulus bounds and centres escaping the domain -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1650000
set_option synthInstance.maxHeartbeats 220000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
namespace ANNS.ChapterIII.Cartan.Boundary.Supporting.Chart

open Filter Metric Set ComplexTangent Hypersurface Defining NormalCoordinates
open scoped ContDiff Topology Matrix ComplexOrder
variable {m : ℕ} {x : H (m+1)} {Ω : Opens (H (m+1))} {ρ : H (m+1) → ℝ}
variable {r : Fin m → ℝ} {R : Base m → ℝ} {A : Adapted ρ x r}
variable (a : Chart Ω ρ x r) {i : Fin m} {δ t : ℝ}

variable {a}

theorem Fits.centres (_k : a.Fits i δ) :
    Tendsto (fun t => a.disc i δ t 0) (𝓝[>] 0) (𝓝 x) := by
  have b : Continuous (fun t : ℝ => point i δ t 0) :=
    (axis_continuous i).comp (continuous_const.prodMk continuous_id)
  have q : Tendsto (fun t => point i δ t 0) (𝓝 0) (𝓝 0) := by
    simpa [point,axis_zero] using b.tendsto 0
  have j := (a.hol 0 a.source).continuousAt.tendsto
  rw [a.center] at j
  exact (j.comp q).mono_left nhdsWithin_le_nhds

theorem Fits.on_circle (_k : a.Fits i δ) (ht : t ∈ Icc 0 δ) :
    MapsTo (a.disc i δ t) (sphere 0 1) (a.circles i δ) :=
  fun z hz => ⟨(z,t),⟨hz,ht⟩,rfl⟩

theorem Fits.centre_in_hull (k : a.Fits i δ) (ht : t ∈ Ioc 0 δ) :
    a.disc i δ t 0 ∈ Radial.carrier (Radial.hull
      ((Subtype.val : Ω → H (m+1)) ⁻¹' a.circles i δ)) := by
  have v : t ∈ Icc 0 δ := ⟨ht.1.le,ht.2⟩
  exact ⟨_,Boundary.centre_in_hull (k.analytic v) (k.inside ht) one_pos (k.on_circle v),rfl⟩

theorem Fits.noncompact (k : a.Fits i δ) (s : Side Ω ρ x) :
    ¬IsCompact (Radial.hull ((Subtype.val : Ω → H (m+1)) ⁻¹' a.circles i δ)) := by
  intro c
  have j := s.defines.mem
  rw [Ω.isOpen.frontier_eq] at j
  have e : IsClosed (Radial.carrier (Radial.hull
      ((Subtype.val : Ω → H (m+1)) ⁻¹' a.circles i δ))) :=
    (c.image continuous_subtypeVal).isClosed
  obtain ⟨y,_,d⟩ := e.mem_of_tendsto k.centres
    (Filter.Eventually.mono (Ioo_mem_nhdsGT k.pos) fun _ ht => k.centre_in_hull ⟨ht.1,ht.2.le⟩)
  exact j.2 (d ▸ y.property)

/-- A maximizer on the whole trace is chosen before the height.
    The comparison with the maximum on each individual circle is explicit. -/
theorem Fits.maximum (k : a.Fits i δ)
    {f : H (m+1) → ℂ} (h : AnalyticOnNhd ℂ f Ω) :
    ∃ y ∈ a.circles i δ, (∀ z ∈ a.circles i δ, ‖f z‖ ≤ ‖f y‖) ∧
      ∀ t ∈ Ioc 0 δ, ∃ w ∈ sphere (0:ℂ) 1,
        (∀ z ∈ sphere (0:ℂ) 1, ‖f (a.disc i δ t z)‖ ≤ ‖f (a.disc i δ t w)‖) ∧
        ‖f (a.disc i δ t 0)‖ ≤ ‖f (a.disc i δ t w)‖ ∧
        ‖f (a.disc i δ t w)‖ ≤ ‖f y‖ := by
  have j : (1:ℂ) ∈ sphere (0:ℂ) 1 := mem_sphere_zero_iff_norm.mpr norm_one
  have b : (a.circles i δ).Nonempty := ⟨_,k.on_circle ⟨le_rfl,k.pos.le⟩ j⟩
  obtain ⟨y,l,p⟩ := k.compact.exists_isMaxOn b (h.continuousOn.norm.mono k.contains)
  refine ⟨y,l,fun _ i => p i,fun t ht => ?_⟩
  have d : t ∈ Icc 0 δ := ⟨ht.1.le,ht.2⟩
  have q : AnalyticOnNhd ℂ (f ∘ a.disc i δ t) (closedBall 0 1) :=
    fun z hz => (h _ (k.inside ht hz)).comp (k.analytic d _ hz)
  obtain ⟨w,hw,o⟩ := (isCompact_sphere (0:ℂ) 1).exists_isMaxOn ⟨1,j⟩
    (q.continuousOn.norm.mono sphere_subset_closedBall)
  refine ⟨w,hw,fun _ hz => o hz,?_,p (k.on_circle d hw)⟩
  exact Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball
    (q.differentiableOn.mono closure_ball_subset_closedBall).diffContOnCl
    (fun _ e => o (frontier_ball_subset_sphere e)) (subset_closure (mem_ball_self one_pos))

end ANNS.ChapterIII.Cartan.Boundary.Supporting.Chart

