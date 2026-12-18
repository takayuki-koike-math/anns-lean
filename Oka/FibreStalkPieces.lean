module

public import Oka.FibreStalkMap

/-! Separate the individual points of a finite fibre while keeping its entire inverse image in the chosen neighbourhoods. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.FibreStalk
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf ComplexStalk
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {R : TopCat.Sheaf RingCat.{0} (TopCat.of X)}
variable {S : TopCat.Sheaf RingCat.{0} (TopCat.of Y)}
variable {U V W : Opens Y} {f : TopCat.of X ⟶ TopCat.of Y} {p : Y}
variable (σ : S ⟶ ((Opens.map f).sheafPushforwardContinuous RingCat
  (Opens.grothendieckTopology Y) (Opens.grothendieckTopology X)).obj R)
variable (c : ℂ →+* Coeff S ⊤) (d : ℂ →+* Coeff R ⊤)
variable (M : SheafOfModules.{0} R) {N : SheafOfModules.{0} R}
variable (hd : (pull σ ⊤).comp c = d)


theorem pieces [T2Space X] (h : FiniteOver f) (hp : p ∈ U)
    (D : Fiber f p → Opens X) (hx : ∀ x, x.val ∈ D x) :
    ∃ (V : Opens Y) (_ : V ≤ U) (_ : p ∈ V) (P : Fiber f p → Opens X),
      (∀ x, P x ≤ D x) ∧ (∀ x, P x ≤ pre f V) ∧ (∀ x, x.val ∈ P x) ∧
      (∀ z ∈ pre f V, ∃ x, z ∈ P x) ∧
      (∀ x y z, z ∈ P x → z ∈ P y → x = y) := by
  let R (x : Fiber f p) := Fiber f p \ {x.val}
  have hc (x : Fiber f p) : IsClosed (R x) := ((h.finite p).subset sdiff_subset).isClosed
  let E (x : Fiber f p) := D x ⊓ (⟨(R x)ᶜ,(hc x).isOpen_compl⟩ : Opens X)
  obtain ⟨V,i,hv,P,k,l,cov,d⟩ := h.shrink hp E (fun x => ⟨hx x,fun e => e.2 rfl⟩)
  refine ⟨V,i,hv,P,fun x => (k x).trans inf_le_left,l,fun x => ?_,cov,d⟩
  obtain ⟨y,hy⟩ := cov _ (Fibres.atFibre hv x).property
  have e : x = y := Subtype.ext (Classical.byContradiction fun he =>
    (k y hy).2 ⟨x.property,he⟩)
  subst y
  exact hy

theorem zero_near (h : FiniteOver f) (hu : p ∈ U) (s : Sec M (pre f U))
    (he : ∀ x : Fiber f p, germ d M (Fibres.atFibre hu x).property s = 0) :
    ∃ (V : Opens Y) (i : V ≤ U), p ∈ V ∧ rst M (pre_le f i) s = 0 := by
  choose D hd j e using fun x => vanishes (he x)
  obtain ⟨W,hw,l⟩ := h.closed p (⨆ x, D x) fun x => Opens.mem_iSup.mpr ⟨x,hd x⟩
  let V := W ⊓ U
  let P := fun x => pre f V ⊓ D x
  refine ⟨V,inf_le_right,⟨hw,hu⟩,?_⟩
  apply local_eq M (A := P) (fun _ => inf_le_left) ?_
  · intro x
    rw [rst_zero,rst_rst]
    have t := congrArg (rst M (inf_le_right (a := pre f V) (b := D x))) (e x)
    rwa [rst_rst,rst_zero] at t
  · intro z hz
    obtain ⟨x,hx⟩ := Opens.mem_iSup.mp (l (show z ∈ pre f W from hz.1))
    exact ⟨x,hz,hx⟩
end Oka.Grauert.FibreStalk
