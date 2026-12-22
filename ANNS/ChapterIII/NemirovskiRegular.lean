module

public import ANNS.ChapterIII.NemirovskiRestriction

/-! # ANNS III.2.191. Noncriticality in an arbitrary admitted chart and stability near the boundary. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1790000
set_option synthInstance.maxHeartbeats 220000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
namespace ANNS.ChapterIII.Nemirovski

set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 5500
open ComplexTangent ComplexGeometry Filter Set Function
open scoped Topology ContDiff Manifold ComplexOrder ComplexConjugate
open ANNS.ChapterII ANNS.ChapterII.Ringed
open ComplexGeometry.AnalyticGeometry Plurisubharmonic Plurisubharmonic.Strict
variable {X : Type} [TopologicalSpace X] {A : Atlas X} {x y : X} {n : ℕ}
variable {ψ f : X → ℝ} {U W : Opens X} {V M : Set X} {b : A.Pure n}

def RegularPoint (A : Atlas X) (ψ : X → ℝ) (x : X) : Prop :=
  ∃ a : Chart X, A.Admits a ∧ x ∈ a.e.source ∧ fderiv ℝ (ψ ∘ a.e.symm) (a.e x) ≠ 0

theorem RegularPoint.chart (r : RegularPoint A ψ x) (h : A.RealCAt ∞ ψ x)
    {d : Chart X} (hd : A.Admits d) (hx : x ∈ d.e.source) :
    fderiv ℝ (ψ ∘ d.e.symm) (d.e x) ≠ 0 := by
  obtain ⟨a,ha,hy,u⟩ := r
  have e : ψ ∘ a.e.symm =ᶠ[𝓝 (a.e x)] (ψ ∘ d.e.symm) ∘ Chart.coord a d id := by
    filter_upwards [(a.e.tendsto_symm hy).eventually (d.e.eventually_left_inverse hx)] with z hz
    exact congrArg ψ hz.symm
  have k : ContDiffAt ℝ ∞ (ψ ∘ d.e.symm) (Chart.coord a d id (a.e x)) := by
    rw [Chart.coord_at hy]
    exact (Atlas.realC_iff hd hx).mp h
  have j : ContDiffAt ℝ ∞ (Chart.coord a d id) (a.e x) :=
    (ha.transition hd hy hx).2.contDiffAt.restrict_scalars ℝ
  intro t
  apply u
  rw [e.fderiv_eq, fderiv_comp _ (k.differentiableAt (by simp)) (j.differentiableAt (by simp)),
    Chart.coord_at hy, id_eq, t]
  rfl

theorem RegularPoint.near (r : RegularPoint A ψ x) (h : A.RealCAt ∞ ψ x) :
    ∀ᶠ y in 𝓝 x, RegularPoint A ψ y := by
  obtain ⟨a,ha,hy,u⟩ := r
  have k : ContDiffAt ℝ ∞ (ψ ∘ a.e.symm) (a.e x) := (Atlas.realC_iff ha hy).mp h
  have l := (k.continuousAt_fderiv (by simp)).eventually_ne u
  filter_upwards [a.e.open_source.eventually_mem hy,(a.e.continuousAt hy).eventually l] with y p q
  exact ⟨a,ha,p,q⟩

theorem regular_open (b : A.Pure n) (x : U) (h : A.RealCAt ∞ ψ x.val) (r : RegularPoint A ψ x.val) :
    RegularPoint (A.openAtlas U) ((U : Set X).domRestrict ψ) x := by
  let c := Atlas.open_pure b U
  refine ⟨⟨n,c.coord x⟩,c.admitted x,c.mem x,?_⟩
  change fderiv ℝ (_ ∘ (c.coord x).symm) (c.coord x x) ≠ 0
  rw [Serre.OnOpen.value b U,(restrict_near b U x ψ).fderiv_eq]
  exact r.chart h (b.admitted x.val) (b.mem x.val)

end ANNS.ChapterIII.Nemirovski

