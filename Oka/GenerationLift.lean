module

public import Oka.GenerationFinite
public import Oka.ExactPush
public import Oka.PointSupportSections

/-! An epimorphism inducing a quotient supported off the exceptional locus remains epi after ordinary pushforward. This is a topological statement for ringed spaces. -/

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

variable {p : Y} (hf : ProperSupport f M) (e : M ⟶ N) [Epi e]
variable (sep : Disjoint (moduleSupport N) (exceptional f (moduleSupport M)))
variable [T2Space X] [NormalSpace X] [T2Space Y] [LocallyCompactSpace Y]

include hf sep e

theorem lift (hv : p ∈ V) (s : Sec N (pre f V)) :
    ∃ (W : Opens Y) (i : W ≤ V), p ∈ W ∧
      ∃ t : Sec M (pre f W), action e _ t = rst N (pre_le f i) s := by
  let K := moduleSupport N ∩ Fiber f p
  have hk : K.Finite := finite hf e sep p
  have hi : K ⊆ pre f V := by
    intro x hx
    change f x ∈ V
    rwa [show f x = p from hx.2]
  obtain ⟨U,i,hu,r,hr⟩ := Relative.lift_near_set e inferInstance s hk hi
  obtain ⟨W,hw,P,hp,j,k,t,ht⟩ := near_set hf hk.isClosed (show K ⊆ Fiber f p from inter_subset_right)
    (sep.mono_left inter_subset_left) r hu
  obtain ⟨L,hl,d⟩ := (hf.mono (Parameter.epi_support M e)).neighbourhood (y := p) P
    (fun x hx h => hp ⟨hx,h⟩)
  let B := L ⊓ W ⊓ V
  have l : B ≤ W := inf_le_left.trans inf_le_right
  have a : B ≤ L := inf_le_left.trans inf_le_left
  have b : B ≤ V := inf_le_right
  refine ⟨B,b,⟨⟨hl,hw⟩,hv⟩,rst M (pre_le f l) t,?_⟩
  apply ((d.mono (pre_le f a) le_rfl).restrict).sec_injective inf_le_left
  have u := congrArg (rst N (show pre f B ⊓ P ≤ P from inf_le_right))
    (congrArg (action e P) ht)
  rw [action_res,action_res,hr] at u
  rw [action_res]
  simp only [rst_rst] at u ⊢
  exact u

theorem epi : Epi ((direct σ).map e) := by
  apply epi_of_lifts
  intro V s p hp
  obtain ⟨W,i,hw,t,ht⟩ := lift hf e sep hp (upstairs σ N V s)
  exact ⟨W,i,hw,(upstairs σ M W).symm t,ht⟩
end Oka.Grauert.Generation
