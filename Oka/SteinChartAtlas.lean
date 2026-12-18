module

public import Oka.SteinFactorBasis
public import Oka.SteinFactorCharts

/-! Restriction of an open analytic chart to its image and construction of an atlas from arbitrary open charts. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {A : Functions X} {B : Functions Y} {j : X → Y} {U : Opens X}

open Stein.Open

theorem Chart.stein_image (c : Chart A B j) (h : SteinOpen A U) :
    ∃ V : Opens Y, (V : Set Y) = j '' (U : Set X) ∧ SteinOpen B V := by
  let k : U → Y := fun x => j x
  have b : Topology.IsOpenEmbedding k :=
    c.emb.comp U.isOpen.isOpenEmbedding_subtypeVal
  let V : Opens Y := ⟨range k,b.isOpen_range⟩
  let e : U ≃ₜ V := b.isEmbedding.toHomeomorph
  refine ⟨V,?_,SteinFactor.stein_homeo (SteinFactor.chart_inverse (e := e) ?_) h⟩
  · ext y
    exact ⟨by rintro ⟨x,rfl⟩; exact ⟨x.val,x.property,rfl⟩,
      by rintro ⟨x,hx,rfl⟩; exact ⟨⟨x,hx⟩,rfl⟩⟩
  refine ⟨e.isOpenEmbedding,?_,?_⟩
  · intro P Q m s
    have i : MapsTo j (up U P) (up V Q) := by
      rintro _ ⟨x,hx,rfl⟩
      exact ⟨e x,m hx,rfl⟩
    obtain ⟨t,ht⟩ := c.pull i s
    exact ⟨t,fun x hx => ht ⟨x.val.val,(up_mem U x.val).mpr x.property⟩
      ((up_mem V (e x.val)).mpr hx)⟩
  · intro P t
    obtain ⟨D,s,hd,hs⟩ := c.forward (up U P) t
    let Q : Opens V := ⟨e '' P,e.isOpenMap _ P.isOpen⟩
    have i : up V Q ≤ D := by
      rintro _ ⟨_,⟨x,hx,rfl⟩,rfl⟩
      rw [← SetLike.mem_coe,hd]
      exact ⟨x.val,⟨x,hx,rfl⟩,rfl⟩
    refine ⟨Q,ρ B.R i s,rfl,fun x hx => ?_⟩
    let y : up V Q := ⟨(e x.val).val,(up_mem V (e x.val)).mpr hx⟩
    exact (hs ⟨x.val.val,(up_mem U x.val).mpr x.property⟩ (i y.property)).trans
      (B.res i y s).symm

theorem atlas_of_charts [LocallyCompactSpace Y]
    (h : ∀ y : Y, ∃ (L : Type) (_ : TopologicalSpace L) (C : Functions L) (k : L → Y),
      Atlas C ∧ Chart C B k ∧ y ∈ range k) : Atlas B := by
  apply SteinFactor.atlas_of_cover
  intro y
  obtain ⟨L,t,C,k,a,c,x,rfl⟩ := h y
  obtain ⟨U,_,hu,H⟩ := a x ⊤ trivial
  obtain ⟨V,d,hv⟩ := c.stein_image H
  exact ⟨V,show k x ∈ (V : Set Y) from d.symm ▸ (show k x ∈ k '' (U : Set L) from
    ⟨x,hu,rfl⟩),hv⟩
end Oka.Grauert
