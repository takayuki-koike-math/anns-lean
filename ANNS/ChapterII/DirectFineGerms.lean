module

public import ANNS.ChapterII.HigherDirectImage
public import ANNS.ChapterII.FineSoft

/-! # ANNS II.3.102, p. 308. Endomorphisms of direct images on a neighbourhood

A stalk downstairs need not be a stalk at any single point above it.
We shrink a representative section downstairs, test the asserted equality on
all stalks over the smaller open set, then take the germ downstairs.
-/

@[expose] public section
noncomputable section

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite AlgebraicGeometry

namespace ANNS.ChapterII.Ringed.Modules

universe u
open SheafModules

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1300000
set_option synthInstance.maxHeartbeats 190000

variable {ι : Type u} {X Y : RingedSpace.{u}} (f : X ⟶ Y)

private theorem sum_on_germ {A : Mod X} (e : ι → (A ⟶ A)) (S : Finset ι)
    {W : Opens X} (s : Sec (ring X) A W) (x : X) (hx : x ∈ W) :
    (∑ i ∈ S, (stalkMap (ring X) x (e i)).hom (germAt (ring X) A s x hx)) =
      germAt (ring X) A (U := W) (∑ i ∈ S, (e i).val.app (op W) s) x hx := by
  unfold germAt
  rw [map_sum]
  exact Finset.sum_congr rfl fun i _ ↦ stalkMap_germ (ring X) x (e i) W hx s

private theorem sum_on_section {A : Mod X} (e : ι → (A ⟶ A)) (S : Finset ι) (g : A ⟶ A)
    {W : Opens X} (s : Sec (ring X) A W)
    (h : ∀ x ∈ W, ∀ z : stalkObj (ring X) x A,
      (∑ i ∈ S, (stalkMap (ring X) x (e i)).hom z) = (stalkMap (ring X) x g).hom z) :
    (∑ i ∈ S, (e i).val.app (op W) s) = g.val.app (op W) s := by
  apply TopCat.Presheaf.section_ext ((toTopSheaf (ring X)).obj A) W
  intro x hx
  exact (sum_on_germ e S s x hx).symm.trans
    ((h x hx _).trans (stalkMap_germ (ring X) x g W hx s))

theorem direct_sum_on_stalk {A : Mod X} (e : ι → (A ⟶ A)) (S : Finset ι) (g : A ⟶ A)
    {y : Y} {U : Opens Y} (hy : y ∈ U)
    (h : ∀ x : X, f.hom.base x ∈ U → ∀ z : stalkObj (ring X) x A,
      (∑ i ∈ S, (stalkMap (ring X) x (e i)).hom z) = (stalkMap (ring X) x g).hom z)
    (t : stalkObj (ring Y) y ((direct f).obj A)) :
    (∑ i ∈ S, (stalkMap (ring Y) y ((direct f).map (e i))).hom t) =
      (stalkMap (ring Y) y ((direct f).map g)).hom t := by
  let D := (direct f).obj A
  obtain ⟨V,hv,s,hs⟩ := TopCat.Presheaf.exists_germ_eq D.val.presheaf (x := y) t
  let W := V ⊓ U
  have hw : y ∈ W := ⟨hv,hy⟩
  let r : Sec (ring Y) D W := D.val.map (V.infLELeft U).op s
  have hr : germAt (ring Y) D r y hw = t :=
    (germ_res (ring Y) D (V.infLELeft U) s y hw).trans hs
  rw [← hr,sum_on_germ (fun i ↦ (direct f).map (e i)) S r y hw]
  refine Eq.trans ?_ (stalkMap_germ (ring Y) y ((direct f).map g) W hw r).symm
  apply congrArg (fun z : Sec (ring Y) D W ↦ germAt (ring Y) D z y hw)
  exact sum_on_section e S g (W := (Opens.map f.hom.base).obj W) r
    (fun x hx ↦ h x hx.2)

/-- The potentially nonzero stalks of the pushed endomorphism lie over its support. -/
theorem direct_stalk_zero {A : Mod X} (e : A ⟶ A) {y : Y} {U : Opens Y} (hy : y ∈ U)
    (h : ∀ x : X, f.hom.base x ∈ U → x ∉ endSupport (ring X) A e) :
    stalkMap (ring Y) y ((direct f).map e) = 0 := by
  apply ModuleCat.hom_ext
  ext t
  have he := direct_sum_on_stalk f (fun _ : PUnit.{u+1} ↦ e) ∅ e hy (by
    intro x hx z
    rw [Finset.sum_empty,zero_off_support (ring X) A e (h x hx)]
    rfl) t
  rw [Finset.sum_empty] at he
  exact he.symm

theorem direct_endSupport {A : Mod X} (hf : IsClosedMap f.hom.base) (e : A ⟶ A) :
    endSupport (ring Y) _ ((direct f).map e) ⊆ f.hom.base '' endSupport (ring X) A e := by
  have hc : IsClosed (f.hom.base '' endSupport (ring X) A e) :=
    hf _ isClosed_closure
  apply closure_minimal _ hc
  intro y hy
  by_contra h
  let U : Opens Y := ⟨(f.hom.base '' endSupport (ring X) A e)ᶜ,hc.isOpen_compl⟩
  exact hy (direct_stalk_zero f e (U := U) h (fun x hx he ↦ hx ⟨x,he,rfl⟩))

end ANNS.ChapterII.Ringed.Modules
