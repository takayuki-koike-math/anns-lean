module

public import ANNS.ChapterIII.UedaPullPolynomial

/-! # ANNS V.4.6. From the glued polar jets to the analytic model on each window -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2630000
set_option synthInstance.maxHeartbeats 220000

open scoped Classical
namespace ANNS.ChapterIII.UedaLevi

set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 7600
open TopologicalSpace ANNS ANNS.ChapterII ComplexGeometry ComplexTangent
open Atlas Filter Set Wirtinger Levi NormalJet NormalJet.Patches
open AnalyticGeometry.Intersection.CurveChange
open scoped Topology Manifold ContDiff ComplexConjugate
variable {X : Type} [TopologicalSpace X] {A : Atlas X} {S : Set X}
    {J : Type} {m k : ℕ} {B : IsSubmanifold A S} {P : Patches A S J 1}
    {x : X} {z : S} {i : J} {t ε δ : ℝ}

namespace PolarJets

variable (R : PolarJets B P m)

def pulled (i : J) := R.s ∘ (adapted P i).symm
def auxiliary (i : J) := R.χ ∘ (adapted P i).symm

theorem pull_regular (hi : z ∈ P.U i) :
    ∀ᶠ y in 𝓝 (adapted P i z.val), ContDiffAt ℝ ∞ (R.regularPart i) y := by
  let e := adapted P i
  filter_upwards [e.open_target.eventually_mem (e.map_source (admitted hi)),
    (e.tendsto_symm (admitted hi)).eventually (R.smooth i z hi)] with y hy hd
  have h := pull_smooth (i := i) (P := P) (e.map_target hy) hd
  change ContDiffAt ℝ ∞ (R.regularPart i) (e (e.symm y)) at h
  rwa [e.right_inv hy] at h

theorem pull_cut (hi : z ∈ P.U i) :
    ∀ᶠ y in 𝓝 (adapted P i z.val), ContDiffAt ℝ ∞ (R.auxiliary i) y := by
  let e := adapted P i
  filter_upwards [e.open_target.eventually_mem (e.map_source (admitted hi))] with y hy
  have h := pull_real (i := i) (P := P) (e.map_target hy) (R.cut _ trivial)
  change ContDiffAt ℝ ∞ (R.auxiliary i) (e (e.symm y)) at h
  rwa [e.right_inv hy] at h

theorem model (hi : z ∈ P.U i) :
    Plane.Model m (adapted P i z.val) (R.regularPart i) (R.pulled i) (R.auxiliary i) := by
  refine ⟨adapted_zero hi,R.pull_regular hi,R.pull_cut hi,?_,R.order hi⟩
  filter_upwards [pull_w (admitted hi),
    ((adapted P i).tendsto_symm (admitted hi)).eventually (R.formula i z hi)]
    with y hw hf hy
  change P.w i ((adapted P i).symm y) = y.2 at hw
  rw [hw] at hf
  exact hf hy

theorem cut_axis (hz : z ∈ R.cover.exceptions) :
    R.auxiliary (R.cover.index z) =ᶠ[𝓝 (adapted P (R.cover.index z) z.val)]
      (fun y => ‖y.1‖ ^ 2) := by
  let i := R.cover.index z
  let e := adapted P i
  have h : z.val ∈ e.source := admitted (R.cover.mem z)
  filter_upwards [e.open_target.eventually_mem (e.map_source h),
    (e.tendsto_symm h).eventually (R.near_critical z hz)] with y hy hc
  change R.χ (e.symm y) = ‖(e (e.symm y)).1‖ ^ 2 at hc
  rwa [e.right_inv hy] at hc

end PolarJets

end ANNS.ChapterIII.UedaLevi
