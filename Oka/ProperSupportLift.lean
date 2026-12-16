module

public import Oka.FiniteFibreShrink
public import Oka.ProperSupport
public import Oka.SupportExcision

/-! An epimorphism of sheaves lifts a section near a finite set. Properness carries the whole nearby support into that region. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Relative
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Stein Stein.Thickening Transfer AnalyticSheaf Cartan Resolution
variable {X : Type} [TopologicalSpace X] {R : TopCat.Sheaf RingCat.{0} (TopCat.of X)}
variable {U V W : Opens X}
variable {Y : Type} [TopologicalSpace Y] {f : TopCat.of X ⟶ TopCat.of Y}
variable {S : TopCat.Sheaf RingCat.{0} (TopCat.of Y)} {D P : Opens Y} {p : Y}
variable {M N : SheafOfModules.{0} R}


theorem lift_near_set [T2Space X] (a : M ⟶ N) (ha : Epi a)
    (s : Sec N U) {K : Set X} (hk : K.Finite) (hi : K ⊆ U) :
    ∃ (V : Opens X) (i : V ≤ U), K ⊆ V ∧ ∃ t, action a V t = rst N i s := by
  choose A i hx t ht using fun x : K => epi_lifts a ha _ s x (hi x.property)
  obtain ⟨Z,hZ,he⟩ := hk.t2_separation
  let B (x : K) : Opens X := A x ⊓ ⟨Z x,(hZ x).2⟩
  let V := ⨆ x, B x
  have hv : V ≤ U := iSup_le fun x => inf_le_left.trans (i x)
  have k (x : K) : B x ≤ V := le_iSup B x
  have g (x : K) : B x ≤ A x := inf_le_left
  have cov : ∀ y ∈ V, ∃ x : K, y ∈ B x := fun _ h => Opens.mem_iSup.mp h
  have hd (x y : K) (z : X) (h : z ∈ B x) (j : z ∈ B y) : x = y :=
    Subtype.ext (he.elim_set x.property y.property z h.2 j.2)
  obtain ⟨v,eq⟩ := Transfer.glue M k cov hd (fun x => rst M (g x) (t x))
  refine ⟨V,hv,fun z hz => Opens.mem_iSup.mpr ⟨⟨z,hz⟩,hx _,(hZ _).1⟩,v,local_eq N k cov _ _ ?_⟩
  intro x
  rw [← action_res,eq,action_res,ht,rst_rst,rst_rst]

variable {L : SheafOfModules.{0} R}

theorem supported_lift [T2Space X] (h : ProperSupport f L) (hp : p ∈ D)
    (hf : (moduleSupport L ∩ Fiber f p).Finite) (a : M ⟶ N) (ha : Epi a)
    (s : Sec N (pre f D)) :
    ∃ (V : Opens Y) (i : V ≤ D), p ∈ V ∧
      ∃ (W : Opens X) (j : W ≤ pre f V), Carries L (pre f V) W ∧
        ∃ t, action a W t = rst N j (rst N (pre_le f i) s) := by
  have hi : moduleSupport L ∩ Fiber f p ⊆ pre f D := by
    intro x hx
    change f x ∈ D
    rwa [show f x = p from hx.2]
  obtain ⟨P,j,hP,t,ht⟩ := lift_near_set a ha s hf hi
  obtain ⟨V,hv,k⟩ := h.neighbourhood P (fun x hx e => hP ⟨hx,e⟩)
  let r : V ⊓ D ≤ V := inf_le_left
  let m : pre f (V ⊓ D) ⊓ P ≤ P := inf_le_right
  refine ⟨V ⊓ D,inf_le_right,⟨hv,hp⟩,_,inf_le_left,(k.mono (pre_le f r) le_rfl).restrict,
    rst M m t,?_⟩
  rw [action_res,ht,rst_rst,rst_rst]

end Oka.Grauert.Relative
