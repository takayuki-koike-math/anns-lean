module

public import Oka.SupportTraceInjection
public import Oka.SupportTraceAcyclic

/-! The stalk of the ordinary direct image via sections on the trace, assuming properness on the support. -/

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
variable [T2Space X] (h : ProperSupport f M)

include h

theorem surjective : Function.Surjective (toSections σ c p M) := by
  intro x
  obtain ⟨D,hD,j,t,e⟩ := CompactTrace.lift (F := under M) x (compact p M h) (subset_univ _)
  obtain ⟨U,hu,i⟩ := h.neighbourhood (y := p) D (fun y hy ey => hD (a := ⟨y,ey⟩) hy)
  let A := pre f U ⊓ D
  have k : Carries M (pre f U) A := fun y a b => ⟨a,i y a b⟩
  have hA : part (Fiber f p) M ⊆ CompactTrace.tr (Fiber f p) A :=
    fun z hz => ⟨contained p f hu z.property,hD hz⟩
  obtain ⟨s,r⟩ := k.sec_onto inf_le_left (rst M inf_le_right (show Sec M D from t))
  refine ⟨germ c _ hu ((upstairs σ M U).symm s),?_⟩
  rw [toSections_germ]
  apply determine M (Fiber f p) hA
  rw [res_trace σ p M hu (show A ≤ pre f U from inf_le_left)]
  have et : Cartan.rr (under M) (show A ≤ pre f U from inf_le_left)
      (upstairs σ M U ((upstairs σ M U).symm s)) =
      Cartan.rr (under M) inf_le_right t := r
  rw [et,CompactTrace.onSec_res,e,Cartan.rr_rr]

def stalk : G c (push σ M) p ≃+ sections f p M :=
  AddEquiv.ofBijective (toSections σ c p M)
    ⟨injective σ c p M h,surjective σ c p M h⟩

theorem stalk_germ (hu : p ∈ U) (s : Sec (push σ M) U) :
    stalk σ c p M h (germ c _ hu s) = ProperBase.restrict σ p M hu s :=
  toSections_germ σ c p M hu s
end Oka.Grauert.SupportTrace
