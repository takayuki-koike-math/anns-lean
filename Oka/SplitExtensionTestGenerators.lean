module

public import Oka.SplitExtensionTest

/-! Multiplication of the image of an arbitrary pair of sections can be tested on any system of local generators. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.SplitExtension
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Stein Transfer AnalyticSheaf SiteSections StalkRing Normalize AnalyticChart RegularSequence AnalyticGerm Stein.Thickening
variable {X : Type} [TopologicalSpace X]
variable {R : TopCat.Sheaf RingCat.{0} (TopCat.of X)} {A : Functions X}
variable {Y : Type} [TopologicalSpace Y]
variable {S : TopCat.Sheaf RingCat.{0} (TopCat.of Y)} {B : Functions Y}
variable {T : Thickening R A} {E : Thickening S B}
variable {f : TopCat.of X ⟶ TopCat.of Y} {g : Grauert.Map A B f}
variable {N : SheafOfModules.{0} S}
variable (l : Layers.Lift T E g) (a : N ⟶ push l.σ (SheafOfModules.unit R))
variable {U V W : Opens Y}

variable {x : X} {I : Type} [Fintype I]

theorem component_span (s : I → Sec N U) (e : Generates N s) (h : x ∈ pre f U)
    (t : Sec N V) (k : x ∈ pre f V) :
    ∃ c : I → stalk R x, germ R k (component l a V t) =
      ∑ i, c i * germ R h (component l a U (s i)) := by
  have p : f x ∈ V ⊓ U := ⟨k,h⟩
  obtain ⟨D,i,hd,c,hc⟩ := e.expand inf_le_right (rst N inf_le_left t) (f x) p
  have hd' : x ∈ pre f D := hd
  refine ⟨fun j => germ R hd' (pull l.σ D (c j)),?_⟩
  rw [← StalkRing.restrict R (pre_le f (i.trans inf_le_left)) hd',← component_cut l a (i.trans inf_le_left),
    ← rst_rst N i inf_le_left t,← hc,map_sum,map_sum]
  apply Finset.sum_congr rfl
  intro r _
  rw [component_scale,component_cut,map_mul,StalkRing.restrict]

omit [Fintype I] in
theorem vanishes_of_generators
    (w : ∀ y : Y, ∃ (U : Opens Y) (_ : y ∈ U) (I : Type) (_ : Fintype I)
      (s : I → Sec N U), Generates N s ∧
        ∀ i j, component l a U (s i) * component l a U (s j) = 0) :
    Vanishes l a := by
  intro V b c
  apply GermFamily.germ_ext
  rintro ⟨x,hx⟩
  let _ := StalkRing.ring T x
  obtain ⟨U,hu,J,fJ,s,e,k⟩ := w (f x)
  obtain ⟨d,hd⟩ := component_span l a s e (x := x) hu b hx
  obtain ⟨p,hp⟩ := component_span l a s e (x := x) hu c hx
  dsimp only
  rw [map_zero,map_mul,hd,hp,Finset.sum_mul]
  apply Finset.sum_eq_zero
  intro i _
  rw [Finset.mul_sum]
  apply Finset.sum_eq_zero
  intro j _
  rw [mul_mul_mul_comm,← map_mul,k,map_zero,mul_zero]
end Oka.Grauert.SplitExtension
