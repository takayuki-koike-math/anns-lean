module

public import ANNS.ChapterIII.CollarGerm

/-! # ANNS III.2.158. Smooth inversion on an open neighbourhood -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1480000
set_option synthInstance.maxHeartbeats 220000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
namespace ANNS.ChapterIII.Bumping.Collar

open Set Filter Metric ComplexTangent Plurisubharmonic
open scoped Topology ContDiff
open Oka.Stein Oka.Grauert
open ANNS.ChapterIII.Bumping.Support
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {A : Functions X} {K : Set X} {U W : Opens X} {v : X → ℝ}
    {p : X} {a b : Coordinate A}
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {z : E} {f : E → E}

theorem Germ.equiv_of_bijective (d : Germ f z) (h : Function.Bijective (fderiv ℝ f z)) :
    ∃ L : E ≃L[ℝ] E, HasFDerivAt f (L : E →L[ℝ] E) z := by
  let L := fderiv ℝ f z
  exact ⟨ContinuousLinearEquiv.ofBijective L (LinearMap.ker_eq_bot.mpr h.1)
    (LinearMap.range_eq_top.mpr h.2),d.diff.hasFDerivAt⟩

/-- An open neighbourhood of the image point consists entirely of
    points where the inverse is smooth, also for infinite order. -/
theorem Germ.ift (d : Germ f z) (h : ∀ u, fderiv ℝ f z u = 0 → u = 0) :
    ∃ e : OpenPartialHomeomorph E E, z ∈ e.source ∧ (e : E → E) = f ∧
      Germ (e.symm : E → E) (f z) := by
  let T := (fderiv ℝ f z).toLinearMap
  have j : Function.Injective T := LinearMap.ker_eq_bot.mp (LinearMap.ker_eq_bot'.mpr h)
  have b : Function.Bijective T := ⟨j,LinearMap.injective_iff_surjective.mp j⟩
  obtain ⟨L,g⟩ := d.equiv_of_bijective b
  let e := d.smooth.toOpenPartialHomeomorph f g (by simp)
  have i : z ∈ e.source := d.smooth.mem_toOpenPartialHomeomorph_source g (by simp)
  have m : (e : E → E) = f := rfl
  have k : ∀ᶠ x in 𝓝 z, IsUnit (fderiv ℝ f x) :=
    (d.smooth.continuousAt_fderiv (by simp)).eventually
      (Units.isOpen.eventually_mem (ContinuousLinearMap.isUnit_iff_bijective.mpr b))
  refine ⟨e,i,m,?_⟩
  change Germ (e.symm : E → E) (e z)
  filter_upwards [e.open_target.mem_nhds (e.map_source i),
    (e.tendsto_symm i).eventually (Eventually.and d.eventually_nhds k)] with y hy p
  have s : Germ f (e.symm y) := p.1
  obtain ⟨B,t⟩ := s.equiv_of_bijective (ContinuousLinearMap.isUnit_iff_bijective.mp p.2)
  exact e.contDiffAt_symm hy (f₀' := B) t s.smooth

end ANNS.ChapterIII.Bumping.Collar
