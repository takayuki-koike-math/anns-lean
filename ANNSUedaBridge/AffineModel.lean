module

public import ANNSUedaBridge.AffinePhi

/-! # ANNS V.4.10. Transfer of the local estimate to the manifold atlas. -/

@[expose] public section
open Set Filter Function
open scoped Topology ContDiff Classical ComplexConjugate
open ANNS.ChapterIII ANNS.ChapterIII.ComplexTangent
open TopologicalSpace ANNS.ChapterIII.ComplexGeometry
open ANNS.ChapterIII.ComplexGeometry.Atlas ANNS.ChapterIII.FlatPrimitive
open scoped Manifold
namespace ANNS.ChapterV.Affine
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1950000
set_option synthInstance.maxHeartbeats 240000
set_option maxRecDepth 6100
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {A : Atlas X} {B : Atlas Y} {J : Type} {n : ℕ}

variable {D : Bundle A B J} {p : Gauge D} {x t : X} {y : Y}
open Calculus
open scoped ComplexOrder
namespace Gauge
namespace Frame.Window
variable {S : Frame p x} (T : Window S)

def test := base S.Z S.F T.M 1
def model := localSum (p.q S.P.i) (T.test ∘ D.π) T.M

theorem continuous_test (ht : t ∈ S.V) : ContinuousAt T.test t :=
  ((continuousAt_const.add ((S.good _ ht).continuousAt.norm.pow 2))).add
    (continuousAt_const.mul ((S.good_F ht).continuousAt.norm.pow 2))

theorem test_center : T.test x = 1 := by
  simp [test,base,Calculus.sq,UedaLevi.modulus,S.zero,S.zero_F]

theorem on_chart (hy : D.π y ∈ T.K) :
    Mild B T.model y ∧ (0 < T.test (D.π y) → (read B T.model y).PosDef) := by
  let e := (B.chart y).e
  let z := e y
  let Z := (S.Z ∘ D.π) ∘ e.symm
  let F := (S.F ∘ D.π) ∘ e.symm
  let W := S.W ∘ e.symm
  let Q := p.q S.P.i ∘ e.symm
  have hu := T.inside hy
  have hz : AnalyticAt ℂ Z z := (S.good _ hu).comp (D.reg y)
  have hf : AnalyticAt ℂ F z := (S.good_F hu).comp (D.reg y)
  have hw : AnalyticAt ℂ W z := S.good_W hu
  have hq : Pluriharmonic.At Q z := p.pluri (S.here hu)
  have hs : Q =ᶠ[𝓝 z] fun t => W t + conj (F t) := by
    have he : p.q S.P.i =ᶠ[𝓝 y] fun w => S.W w + conj (S.F (D.π w)) := by
      filter_upwards [D.reg.continuous.continuousAt.eventually (S.V.isOpen.mem_nhds hu)]
        with w hw' using S.split hw'
    exact he.comp_tendsto (e.tendsto_symm (B.mem y))
  have hZ : ‖Z z‖ ≤ 1 := by
    simp only [Z,z,comp_apply,e.left_inv (B.mem y)]
    exact (T.small _ hy).1
  have hF : ‖F z‖ ≤ 1 := by
    simp only [F,z,comp_apply,e.left_inv (B.mem y)]
    exact (T.small _ hy).2
  have h := local_positive hq hs hw hz hf hZ hF T.nonneg (le_refl 1) (S.coordinates hu)
  have hk : ContDiffAt ℝ ∞ (base Z F T.M 1) z :=
    base_smooth (hz.contDiffAt.restrict_scalars ℝ) (hf.contDiffAt.restrict_scalars ℝ) _ _
  refine ⟨⟨local_smooth le_rfl (p.smooth_q (S.here hu)) hk T.M,h.1⟩,?_⟩
  intro he
  apply h.2
  change 0 < T.test (D.π (e.symm (e y)))
  rwa [e.left_inv (B.mem y)]

end Frame.Window
end Gauge

end
end ANNS.ChapterV.Affine
