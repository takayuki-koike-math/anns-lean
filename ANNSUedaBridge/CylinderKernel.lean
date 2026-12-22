module

public import ANNSUedaBridge.CylinderHorizontal

/-! # ANNS III.3.12. Uniform bounds for sums over repeated horizontal patches. -/

@[expose] public section
open Set Function TopologicalSpace Filter Metric
open scoped Topology Classical
open ANNS.ChapterIV.Suspension
namespace ANNS.ChapterIII.Dynamics
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1760000
set_option synthInstance.maxHeartbeats 270000
set_option Elab.async false
namespace Renormalization
variable {A B K C M N r R a b c k s t x y : ℝ} {i j n m : ℤ}
  {z w u : ℂ} {f g h : ℝ → ℂ} {F G H : ℂ → ℂ}
open MeasureTheory


theorem Horizontal.zero (hN : 0 ≤ N) : Horizontal N (fun _ => 0) :=
  ⟨fun x => by simpa using hN,fun _ => 0,fun _ => 0,fun x => hasDerivAt_const x _,
    fun x => hasDerivAt_const x _,continuous_const,fun x => by simpa using hN,
    fun x => by simpa using hN⟩

theorem Horizontal.scale (d : Horizontal N g) (hz : ‖z‖ ≤ 1) :
    Horizontal N (fun x => z * g x) := by
  have h (a : ℂ) (ha : ‖a‖ ≤ N) : ‖z * a‖ ≤ N := by
    rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) hz).trans ha
  obtain ⟨u,v,hu,hv,hc,bu,bv⟩ := d.derivatives
  exact ⟨fun x => h _ (d.value x),fun x => z * u x,fun x => z * v x,
    fun x => (hu x).const_mul z,fun x => (hv x).const_mul z,continuous_const.mul hc,
    fun x => h _ (bu x),fun x => h _ (bv x)⟩

theorem Profile.patch (d : Profile M f) (hN : 0 ≤ N)
    {U : ℝ → ℝ → ℂ} (hc : Continuous (uncurry U))
    (e : ∀ y, Horizontal (N * envelope y) (U y)) :
    Patch (4*M*N) (fun y x => f x * U y x) := by
  refine ⟨by have := d.pos; positivity,(d.smooth.continuous.comp continuous_snd).mul hc,fun y => ?_⟩
  rw [mul_assoc (4*M)]
  exact d.mul (e y)

end Renormalization
end
end ANNS.ChapterIII.Dynamics
