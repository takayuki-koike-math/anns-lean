module

public import Oka.GlobalZerosAll

/-! A compact analytic subset of a Stein space is cut out globally by a finite tuple. One extra equation removes the residual zero set. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.GlobalZeros
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf Cartan StalkRing Stein.Thickening _root_.Oka.Grauert.Nullstellensatz
variable {Y : Type} [TopologicalSpace Y] {B : Functions Y}
variable {U V W : Opens Y} {p : Y} {E : Set Y}

variable [T2Space Y] [LocallyCompactSpace Y] [SigmaCompactSpace Y]
variable (H : IsStein B)
include H

theorem cut (a : AnalyticSubset B E) (k : IsCompact E) :
    ∃ (J : Type) (_ : Fintype J) (f : J → B.Global), zeroSet (unthick B) f = E := by
  obtain ⟨I,i,t,U,l,h,z⟩ := H.equations_near a k
  let L := zeroSet (unthick B) t
  let g (x : L) := if x.val ∈ E then (0 : ℂ) else 1
  have e : Stein.Regular B L g := by
    intro x
    by_cases hx : x.val ∈ E
    · refine ⟨U,l hx,0,fun y hy => ?_⟩
      unfold g
      rw [map_zero,ite_eq_left ((z y.val y.property).mpr hy)]
    refine ⟨⟨Eᶜ,a.closed.isOpen_compl⟩,hx,1,fun y _ => ?_⟩
    unfold g
    rw [map_one,ite_eq_right y.property]
  obtain ⟨s,hs⟩ := H.extend (analytic (unthick B) t) e
  refine ⟨Option I,inferInstance,fun j => j.elim s t,?_⟩
  ext y
  constructor
  · intro hy
    have yl : y ∈ L := fun j => hy (some j)
    by_contra hn
    have h1 : B.val s y = 1 := (hs ⟨y,yl⟩).trans (ite_eq_right hn)
    exact one_ne_zero (h1.symm.trans (hy none))
  intro hy
  have yl : y ∈ L := fun j => h j y hy
  rintro (_|j)
  · exact (hs ⟨y,yl⟩).trans (ite_eq_left hy)
  · exact h j y hy

variable {S : TopCat.Sheaf RingCat.{0} (TopCat.of Y)}
variable (D : Thickening S B) (hs : Coherent S (SheafOfModules.unit S))
include hs
theorem cut_thick (a : AnalyticSubset B E) (k : IsCompact E) :
    ∃ (J : Type) (_ : Fintype J) (f : J → Coeff S ⊤), zeroSet D f = E := by
  obtain ⟨J,_,f,e⟩ := cut H a k
  choose s h using fun j => D.map_surjective H hs (f j)
  refine ⟨J,inferInstance,s,?_⟩
  rw [← e]
  ext y
  change (∀ j, B.val (D.map ⊤ (s j)) y = 0) ↔ ∀ j, B.val (f j) y = 0
  simp only [h]
end Oka.Grauert.GlobalZeros
