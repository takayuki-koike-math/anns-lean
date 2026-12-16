module

public import Oka.ProductStein

/-! Open rectangles, products of Stein spaces and the atlas of a product of reduced analytic spaces. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Cartesian
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Stein Transfer AnalyticSheaf Stein.Open
variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
variable {A : Functions X} {B : Functions Y} {C : Functions Z}
variable {I J K : Type} [Fintype I] [Fintype J] [Fintype K]
variable {U : Opens X} {V : Opens Y} {W : Opens (X × Y)}
variable (a : Atlas A) (b : Atlas B)


def box (U : Opens X) (V : Opens Y) : Opens (X × Y) :=
  ⟨(U : Set X) ×ˢ (V : Set Y),U.isOpen.prod V.isOpen⟩

def rect (U : Opens X) (V : Opens Y) : box U V ≃ₜ U × V :=
  Homeomorph.Set.prod (U : Set X) (V : Set Y)

theorem data (U : Opens X) (V : Opens Y) :
    Data (onOpen A U) (onOpen B V) (onOpen (product a b) (box U V)) (rect U V) where
  fst := (fstMap a b).pull_global (show box U V ≤ pre (left X Y) U from fun _ h => h.1)
  snd := (sndMap a b).pull_global (show box U V ≤ pre (right X Y) V from fun _ h => h.2)
  calculus := calculus a b _
  rep := by
    intro x I J fI fJ s t hs ht D hd v
    let W := box U V
    let z : up W D := ⟨x.val,(up_mem W x).mpr hd⟩
    let l := extend U ((onOpen A U).tuple s)
    let r := extend V ((onOpen B V).tuple t)
    obtain ⟨g,hg,eg⟩ := regular a b v z (test_on_open s _ hs) (test_on_open t _ ht)
    have e (y : W) : pair l r y.val =
        ((onOpen A U).tuple s ((rect U V) y).1,(onOpen B V).tuple t ((rect U V) y).2) :=
      Prod.ext (extend_on _ ((rect U V) y).1) (extend_on _ ((rect U V) y).2)
    refine ⟨g,(e x) ▸ (show AnalyticAt ℂ g (pair l r x.val) from hg),?_⟩
    filter_upwards [(continuous_subtypeVal.tendsto x).eventually eg] with y hy h
    exact (hy ((up_mem W y).mpr h)).trans (congrArg g (e y))

theorem box_stein (hu : SteinOpen A U) (hv : SteinOpen B V) :
    SteinOpen (product a b) (box U V) := (data a b U V).stein hu hv

theorem small_box (x : X × Y) (h : x ∈ W) :
    ∃ (U : Opens X) (V : Opens Y), x.1 ∈ U ∧ x.2 ∈ V ∧ box U V ≤ W := by
  have hw : (W : Set (X × Y)) ∈ 𝓝 (x.1,x.2) := W.isOpen.mem_nhds h
  rw [nhds_prod_eq,mem_prod_iff] at hw
  obtain ⟨P,hP,Q,hQ,i⟩ := hw
  obtain ⟨U,hU,oU,hu⟩ := mem_nhds_iff.mp hP
  obtain ⟨V,hV,oV,hv⟩ := mem_nhds_iff.mp hQ
  exact ⟨⟨U,oU⟩,⟨V,oV⟩,hu,hv,fun _ h => i ⟨hU h.1,hV h.2⟩⟩

theorem atlas : Atlas (product a b) := by
  intro x W h
  obtain ⟨U,V,hu,hv,i⟩ := small_box x h
  obtain ⟨P,e,hP,hP'⟩ := a _ U hu
  obtain ⟨Q,f,hQ,hQ'⟩ := b _ V hv
  exact ⟨box P Q,fun _ h => i ⟨e h.1,f h.2⟩,⟨hP,hQ⟩,box_stein a b hP' hQ'⟩
end Oka.Grauert.Cartesian
