module

public import Oka.SplitExtensionDirections
public import Oka.AnalyticChartJetPresentation

/-! Split extensions by any finite type module preserve local analytic presentations. No flatness, compactness, or separation axiom is required. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.SplitExtension
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Stein Transfer AnalyticSheaf SiteSections StalkRing Normalize AnalyticChart RegularSequence AnalyticGerm Stein.Thickening
variable {X : Type} [TopologicalSpace X]
variable {R : TopCat.Sheaf RingCat.{0} (TopCat.of X)} {A : Functions X}
variable (T : Thickening R A) (M : SheafOfModules.{0} R)
variable {U W P Q : Opens X} {x : X} {I : Type}

theorem presented (m : M.IsFiniteType) {d : ℂ →+* Coeff R ⊤} (p : Presented T d) :
    Presented (thickening T M m) (scalars T M d) := by
  intro x
  obtain ⟨U,hx,I,fi,s,h⟩ := generating m x
  obtain ⟨Y,tY,B,b,j,μ,k⟩ := p x
  let a (t : X) := (into T M m t).comp (μ t)
  let n (i : I) := direction T M (s i)
  suffices w : FirstOrder (thickening T M m) (scalars T M d) b j a n x from w.presentedAt
  refine ⟨k.cont,?_,?_,?_,fun y l r => directions_zero T M _ _ y,
    fun i => local_direction T M (s i) hx,?_⟩
  · filter_upwards [k.residue] with y hy r
    exact (eval_pullAt (projection T M m) y (μ y r)).trans (hy r)
  · filter_upwards [k.constants] with y hy w
    exact (congrArg (into T M m y) (hy w)).trans (projection_preserves T M m d y w)
  · intro w hw
    exact (k.sections w hw).pull (projection T M m)
  intro t
  obtain ⟨r,c,e⟩ := generate_at T M m s h hx t
  obtain ⟨r',hr⟩ := k.onto r
  choose c' hc using fun i => k.onto (c i)
  exact ⟨r',c',by simpa only [a,n,RingHom.comp_apply,hr,hc] using e⟩
end Oka.Grauert.SplitExtension
