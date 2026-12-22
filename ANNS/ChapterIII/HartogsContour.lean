module

public import Oka.Family

/-! # ANNS III.2.147. Holomorphic dependence of the Cauchy integral on all coordinates -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 220000

open Complex Set Filter Metric Oka.Cauchy
open scoped Topology Classical
namespace ANNS.ChapterIII.Hartogs.Figure

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    {U : Set (E × ℂ)} {f : E × ℂ → ℂ} {D : Set E} {p : E × ℂ} {z : E} {w : ℂ}
    {r s R ρ σ : ℝ}

/-- Only a circle in the last coordinate is used to define the candidate. -/
def contour (f : E × ℂ → ℂ) (ρ : ℝ) (p : E × ℂ) :=
  (2 * (Real.pi : ℂ) * I)⁻¹ * ∮ y in C(0, ρ), (y - p.2)⁻¹ • f (p.1,y)

theorem contour_analytic (hρ : 0 < ρ) (ho : IsOpen D)
    (hf : AnalyticOnNhd ℂ f (D ×ˢ sphere 0 ρ)) :
    AnalyticOnNhd ℂ (contour f ρ) (D ×ˢ ball 0 ρ) := by
  let S := sphere (0:ℂ) ρ
  let a : C(S,ℂ) := ⟨Subtype.val,continuous_subtypeVal⟩
  obtain ⟨g,hg,he⟩ := Families.lift (families E) ho (fun z (t : S) => f (z,a t))
    (hf.continuousOn.comp (continuous_fst.prodMk (a.continuous.comp continuous_snd)).continuousOn
      (fun p hp => ⟨hp.1,p.2.property⟩))
    (fun t z hz => ((hf (z,a t) ⟨hz,t.property⟩).differentiableAt.comp z
      (differentiableAt_id.prodMk (differentiableAt_const (a t)))).differentiableWithinAt)
  let L := circleFunctional 0 ρ hρ.le
  intro p hp
  have ha : ∀ t,a t ≠ p.2 := fun t => sphere_ne hp.2 t
  have ht : AnalyticAt ℂ (fun p : E × ℂ => (2 * (Real.pi : ℂ) * I)⁻¹ *
      L (Ring.inverse (a - p.2 • (1 : C(S,ℂ))) * g p.1)) p :=
    analyticAt_const.mul ((L.analyticAt _).comp_of_eq
      (((kernel_analytic a p.2 ha).comp_of_eq analyticAt_snd rfl).mul
        ((hg p.1 hp.1).comp_of_eq analyticAt_fst rfl)) rfl)
  apply ht.congr
  filter_upwards [(ho.prod isOpen_ball).eventually_mem hp] with q hq
  have hq' : ∀ t,a t ≠ q.2 := fun t => sphere_ne hq.2 t
  apply congrArg ((2 * (Real.pi : ℂ) * I)⁻¹ * ·)
  apply circleFunctional_eq
  intro y hy
  rw [ContinuousMap.mul_apply,kernelInverse_apply _ _ hq',he _ hq.1]
  rfl

end ANNS.ChapterIII.Hartogs.Figure