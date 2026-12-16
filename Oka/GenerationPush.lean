module

public import Oka.GenerationExtension
public import Oka.PushEquations

/-! Global sections of the direct image generate the original sheaf along isolated points of supported fibres. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Generation
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf Cartan FibrePairs Thickening
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {R : TopCat.Sheaf RingCat.{0} (TopCat.of X)}
variable {S : TopCat.Sheaf RingCat.{0} (TopCat.of Y)}
variable {f : TopCat.of X ⟶ TopCat.of Y}
variable (σ : S ⟶ ((Opens.map f).sheafPushforwardContinuous RingCat
  (Opens.grothendieckTopology Y) (Opens.grothendieckTopology X)).obj R)
variable {M N : SheafOfModules.{0} R}
variable {x y : X} {Z K L : Set X} {E : Set Y} {V W : Opens Y} {U P Q : Opens X}
variable {I : Type}

def SpansAt (M : SheafOfModules.{0} R) (s : I → Sec M ⊤) (x : X) : Prop :=
  ∀ {P : Opens X} (t : Sec M P) (hp : x ∈ P), t ∈ nearSpan M s le_top x hp

def Generated (M : SheafOfModules.{0} R) (x : X) : Prop :=
  SpansAt M (id : Sec M ⊤ → Sec M ⊤) x

theorem generated_of_spans {s : I → Sec M ⊤} (h : SpansAt M s x) : Generated M x := by
  intro P t hp
  obtain ⟨U,i,hx,hs⟩ := h t hp
  exact ⟨U,i,hx,Submodule.span_mono (by rintro _ ⟨j,rfl⟩; exact ⟨s j,rfl⟩) hs⟩

theorem spans_on {s : I → Sec M ⊤} :
    Generates M (fun i => rst M (le_top (a := U)) (s i)) ↔
    ∀ x ∈ U, SpansAt M s x := by
  constructor
  · intro h y hy W t ht
    let i : W ⊓ U ≤ W := inf_le_left
    obtain ⟨Z,k,hz,e⟩ := h inf_le_right (rst M i t) y ⟨ht,hy⟩
    refine ⟨Z,k.trans i,hz,?_⟩
    simpa only [spanAt,rst_rst] using e
  · intro h W i t y hy
    obtain ⟨Z,k,hz,e⟩ := h y (i hy) t hy
    refine ⟨Z,k,hz,?_⟩
    simpa only [spanAt,rst_rst] using e

include σ in
theorem pull_span (s : I → Sec (push σ M) ⊤) {t : Sec (push σ M) V}
    (h : t ∈ spanAt (push σ M) s le_top) :
    upstairs σ M V t ∈ spanAt M (fun i => upstairs σ M ⊤ (s i)) le_top := by
  unfold spanAt at h
  induction h using Submodule.span_induction with
  | mem _ ha =>
    obtain ⟨j,rfl⟩ := ha
    rw [up_rst]
    exact Submodule.subset_span ⟨j,rfl⟩
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add _ _ _ _ l r => rw [map_add]; exact Submodule.add_mem _ l r
  | smul a _ _ l => rw [up_smul]; exact Submodule.smul_mem _ _ l

variable [T1Space X] [NormalSpace X]
variable (hf : ProperSupport f M)
include hf in
theorem of_push (hx : x ∉ exceptional f (moduleSupport M))
    (s : I → Sec (push σ M) ⊤) (h : SpansAt (push σ M) s (f x)) :
    SpansAt M (fun i => upstairs σ M ⊤ (s i)) x := by
  intro U t hu
  obtain ⟨W,hw,P,hp,i,j,r,he⟩ := extend hf hx hu t
  obtain ⟨V,k,hv,hg⟩ := h ((upstairs σ M W).symm r) hw
  have l := pull_span σ s hg
  rw [up_rst,AddEquiv.apply_symm_apply] at l
  let Q := P ⊓ pre f V
  have e := congrArg (rst M (show Q ≤ P from inf_le_left)) he
  have d := span_cut l (show Q ≤ pre f V from inf_le_right)
  simp only [rst_rst] at e d
  refine ⟨Q,inf_le_left.trans i,⟨hp,hv⟩,?_⟩
  rw [← e]
  exact d
end Oka.Grauert.Generation
