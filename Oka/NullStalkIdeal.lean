module

public import Oka.NullGenerators

/-! The stalkwise radical is exactly the ideal of germs of functions vanishing on the common zero set. Local generators work on one whole neighbourhood. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Nullstellensatz
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf Cartan StalkRing Stein.Thickening
variable {Y : Type} [TopologicalSpace Y] {B : Functions Y}
variable {S : TopCat.Sheaf RingCat.{0} (TopCat.of Y)}
variable {U V W : Opens Y} {p : Y} {J : Type} [Fintype J]
variable (D : Thickening S B) (b : Atlas B)
variable {Z : Set Y} {I : Type} [Fintype I]
variable (f : J → Coeff S ⊤)

abbrev radicalAt (p : Y) : Ideal (stalk S p) :=
  let _ := StalkRing.ring D p
  (idealAt f p).radical

theorem represent (x : stalk S p) (hx : x ∈ radicalAt D f p) (hp : p ∈ U)
    (b : Atlas B) :
    ∃ (V : Opens Y) (_ : V ≤ U) (hv : p ∈ V) (v : Sec (sheaf D (zeroSet D f)) V),
      germ S hv v.val = x := by
  obtain ⟨W,i,hw,g,rfl⟩ := StalkRing.repr x hp
  have he := (local_iff D b hw (fun j => ρ S le_top (f j)) g).mp
    (by rw [restricted]; exact hx)
  obtain ⟨L,hL,oL,x⟩ := mem_nhds_iff.mp he
  let V : Opens Y := W ⊓ ⟨L,oL⟩
  have k : V ≤ W := inf_le_left
  have hv : p ∈ V := ⟨hw,x⟩
  have h : B.vanishes (zeroSet D f) (D.map V (ρ S k g)) := by
    intro y hy
    rw [eval_res]
    exact hL y.property.2 _ fun j => (eval_res D _ _ _).trans (hy j)
  exact ⟨V,k.trans i,hv,⟨_,h⟩,StalkRing.restrict S k hv g⟩

include b
theorem of_section (hp : p ∈ U) (v : Sec (sheaf D (zeroSet D f)) U) :
    germ S hp v.val ∈ radicalAt D f p := by
  have h : VanishesOn D (fun j => ρ S (le_top : U ≤ ⊤) (f j)) v.val := by
    intro y hy
    exact eval D v y (fun j => (eval_res D _ _ _).symm.trans (hy j))
  have e := member D b hp _ _ h
  rw [restricted] at e
  exact e

theorem generators (s : I → Sec (sheaf D (zeroSet D f)) U)
    (hs : Generates _ s) (hp : p ∈ U) :
    generated (fun j => (s j).val) hp = radicalAt D f p := by
  refine le_antisymm (Ideal.span_le.mpr (range_subset_iff.mpr
    fun j => of_section D b f hp (s j))) ?_
  intro x hx
  obtain ⟨V,k,hv,v,rfl⟩ := represent D f x hx hp b
  obtain ⟨T,l,ht,c,hc⟩ := hs.expand k v p hv
  let N := sheaf D (zeroSet D f)
  have e := congrArg (fun z : Sec N T => z.val) hc
  change (∑ j, c j • rst N (l.trans k) (s j)).val = _ at e
  rw [Submodule.coe_sum] at e
  change (∑ j, c j * ρ S (l.trans k) (s j).val) = ρ S l v.val at e
  apply Ideal.mem_span_range_iff_exists_fun.mpr
  refine ⟨fun j => germ S ht (c j),?_⟩
  simpa only [map_sum,map_mul,StalkRing.restrict] using congrArg (germ S ht) e
end Oka.Grauert.Nullstellensatz
