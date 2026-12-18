module

public import Oka.SupportTraceSupport

/-! Restriction is injective when inverse-image neighbourhoods are cofinal along the support only. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.SupportTrace
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf Cartan ComplexStalk ProperBase
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {R : TopCat.Sheaf RingCat.{0} (TopCat.of X)}
variable {S : TopCat.Sheaf RingCat.{0} (TopCat.of Y)}
variable {U V W : Opens Y} {f : TopCat.of X ⟶ TopCat.of Y}
variable (σ : S ⟶ ((Opens.map f).sheafPushforwardContinuous RingCat
  (Opens.grothendieckTopology Y) (Opens.grothendieckTopology X)).obj R)
variable (c : ℂ →+* Coeff S ⊤) (p : Y)
variable (M : SheafOfModules.{0} R) {N : SheafOfModules.{0} R}
variable (h : ProperSupport f M)

include h in
theorem injective : Function.Injective (toSections σ c p M) := by
  rw [injective_iff_map_eq_zero]
  intro w e
  obtain ⟨U,_,hu,s,rfl⟩ := repr w (show p ∈ (⊤ : Opens Y) from trivial)
  rw [toSections_germ] at e
  obtain ⟨D,hD,j,r⟩ := CompactTrace.sections_zero (F := under M) (contained p f hu)
    (upstairs σ M U s) e
  obtain ⟨V,hv,t⟩ := h.neighbourhood (y := p) D (fun _ _ hx => hD hx)
  have i : V ⊓ U ≤ U := inf_le_right
  let A := pre f (V ⊓ U)
  have k : Carries M A (A ⊓ D) :=
    fun x hx hs => ⟨hx,t x (pre_le f inf_le_left hx) hs⟩
  have a : rst (push σ M) i s = 0 := by
    apply (upstairs σ M (V ⊓ U)).injective
    rw [map_zero,up_rst]
    apply k.sec_injective inf_le_left
    rw [rst_zero,rst_rst]
    have e' := congrArg (Cartan.rr (under M) (inf_le_right (a := A) (b := D))) r
    rw [Cartan.rr_rr,map_zero] at e'
    exact e'
  rw [← at_res c i (show p ∈ V ⊓ U from ⟨hv,hu⟩) s,a,at_zero]

theorem res_trace {D : Opens X} (hu : p ∈ U) (i : D ≤ pre f U)
    (s : Sec (push σ M) U) :
    Cartan.rr (trace f p M) (le_top : CompactTrace.tr (Fiber f p) D ≤ ⊤)
      (restrict σ p M hu s) =
    CompactTrace.onSec (Fiber f p) (under M) D
      (Cartan.rr (under M) i (upstairs σ M U s)) := by
  rw [CompactTrace.onSec_res]
  unfold ProperBase.restrict CompactTrace.restrictTop
  rw [AddMonoidHom.comp_apply,AddMonoidHom.comp_apply,Cartan.rr_rr]
  rfl
end Oka.Grauert.SupportTrace
