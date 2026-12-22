module

public import ANNS.ChapterIII.UedaFlatTerms
public import ANNS.ChapterIII.JetSmoothRemainder

/-! # ANNS V.4.6. Application to smooth jets with normal factors -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2170000
set_option synthInstance.maxHeartbeats 220000

open scoped Classical
namespace ANNS.ChapterIII.UedaLevi

set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 7600
open Filter Set Wirtinger Levi
open scoped Topology ContDiff ComplexConjugate
variable {m k : ℕ} {p y : ℂ × ℂ} {f g : ℂ × ℂ → ℂ} {χ : ℂ × ℂ → ℝ} {t ε : ℝ}

namespace Plane

open ANNS ANNS.ChapterII ComplexGeometry NormalJet

theorem Flat.holomorphic (hf : AnalyticAt ℂ f p) : Flat p f := by
  refine ⟨hf.contDiffAt.restrict_scalars ℝ,?_⟩
  filter_upwards [hf.eventually_analyticAt] with y hy
  apply levi_zero_Db _ T
  exact hy.eventually_analyticAt.mono fun _ h => Db_holomorphic h.differentiableAt _

variable {X : Type} [TopologicalSpace X] {A : Atlas X} {x : X}
    {e : ℂ × ℂ → X} {w r : X → ℂ}

theorem remainder (hr : Remainder A w x k r) (he : Tendsto e (𝓝 p) (𝓝 x))
    (hd : ∀ f : X → ℂ, Nice A f x → ContDiffAt ℝ 2 (f ∘ e) p)
    (hw : w ∘ e =ᶠ[𝓝 p] Prod.snd) :
    ContDiffAt ℝ 2 (r ∘ e) p ∧ TangentOrder p k (r ∘ e) := by
  induction hr with
  | smooth h => exact ⟨hd _ h,.base (hd _ h)⟩
  | @step k f _ ih =>
    have eq : (fun y => y.2 * (f ∘ e) y) =ᶠ[𝓝 p] (fun y => w y * f y) ∘ e :=
      hw.symm.mono fun y hy => congrArg (fun a => a * f (e y)) hy
    exact ⟨(contDiffAt_snd.mul ih.1).congr_of_eventuallyEq eq.symm,(ih.2.step ih.1).congr eq⟩
  | add _ _ ih ig => exact ⟨ih.1.add ig.1,ih.2.add ig.2 ih.1 ig.1⟩
  | conjugate _ ih => exact ⟨smooth_co ih.1,ih.2.conjugate ih.1⟩
  | congr _ eq ih =>
    have t := eq.comp_tendsto he
    exact ⟨ih.1.congr_of_eventuallyEq t.symm,ih.2.congr t⟩

theorem local_limits (hm : 0 < m) (hp : p.2 = 0)
    (h : Flat p f) (h' : ContDiffAt ℝ 2 g p) (hr : TangentOrder p (m+1) g) :
    let B := fun y => -f y + g y
    PoleLimits (puncture p) p (pole m B) (N m) T (D B p T) (D (co B) p T) :=
  limits hm hp (h.smooth.neg.add h') (correction h hr h')

end Plane

end ANNS.ChapterIII.UedaLevi
