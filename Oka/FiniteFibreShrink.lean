module

public import Oka.GrauertProperCover
public import Oka.LocalImage

/-! Local lifting over a single finite fibre. Neighbouring fibres are unrestricted. -/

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


theorem separate [T2Space X] (h : IsProperMap f) (hp : p ∈ D)
    (hf : (Fiber f p).Finite)
    (Ω : Fiber f p → Opens X) (hd : ∀ x, x.val ∈ Ω x) :
    ∃ (V : Opens Y) (_ : V ≤ D) (_ : p ∈ V) (A : Fiber f p → Opens X),
      (∀ x, A x ≤ Ω x) ∧ (∀ x, A x ≤ pre f V) ∧ (∀ z ∈ pre f V, ∃ x, z ∈ A x) ∧
      (∀ x y z, z ∈ A x → z ∈ A y → x = y) := by
  obtain ⟨N,hN,he⟩ := hf.t2_separation
  let B (x : Fiber f p) : Opens X := Ω x ⊓ ⟨N x,(hN x).2⟩
  obtain ⟨W,hpW,hs⟩ := neighbourhood (p := p) (D := ⨆ x, B x) h (fun x =>
    Opens.mem_iSup.mpr ⟨x,hd x,(hN x).1⟩)
  let V := W ⊓ D
  refine ⟨V,inf_le_right,⟨hpW,hp⟩,fun x => B x ⊓ pre f V,
    fun _ => inf_le_left.trans inf_le_left,fun _ => inf_le_right,?_,?_⟩
  · intro z hz
    obtain ⟨x,hx⟩ := Opens.mem_iSup.mp (hs (pre_le f (show V ≤ W from inf_le_left) hz))
    exact ⟨x,hx,hz⟩
  · intro x y z hx hy
    exact Subtype.ext (he.elim_set x.property y.property z hx.1.2 hy.1.2)


theorem push_lift_at [T2Space X] (h : IsProperMap f) (hp : p ∈ D)
    (hf : (Fiber f p).Finite) (a : M ⟶ N) (ha : Epi a)
    (s : Sec N (pre f D)) :
    ∃ (V : Opens Y) (i : V ≤ D), p ∈ V ∧ ∃ t,
      action a (pre f V) t = rst N (pre_le f i) s := by
  choose A i hx t ht using fun x : Fiber f p => epi_lifts a ha _ s x
    (show x.val ∈ pre f D by change f x.val ∈ D; rw [x.property]; exact hp)
  obtain ⟨V,j,hv,B,hB,hV,hc,hd⟩ := separate h hp hf A hx
  obtain ⟨z,hz⟩ := Transfer.glue M hV hc hd (fun x => rst M (hB x) (t x))
  refine ⟨V,j,hv,z,local_eq N hV hc _ _ ?_⟩
  intro x
  rw [← action_res,hz,action_res,ht,rst_rst,rst_rst]

end Oka.Grauert.Relative
