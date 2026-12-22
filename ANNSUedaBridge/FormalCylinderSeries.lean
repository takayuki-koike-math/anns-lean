module

public import ANNSUedaBridge.FormalCylinderHolomorphic

/-! # ANNS IV.2.10. Coefficient sections on one common open and the local jet criterion -/

@[expose] public section
open Set Function TopologicalSpace Filter Topology
namespace ANNS.ChapterIV.JetTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1550000
set_option synthInstance.maxHeartbeats 260000
set_option Elab.async false

open scoped Classical
namespace FormalCylinder

open CategoryTheory Opposite AlgebraicGeometry
open ANNS.ChapterII Ringed ANNS.ChapterIII ComplexGeometry AnalyticGeometry
open Coherence QuotientCoherence FormalPrinciple.Change Tower

open Oka.AnalyticSheaf
open FormalDisc
variable {d r : ℕ} {U : Opens (E d)} {V W : Opens U}

abbrev Series (V : Opens U) (r : ℕ) := PS r (HolRing V)

def pointSeries (r : ℕ) (z : V) : Series V r →+* PS r (G d) :=
  MvPowerSeries.map (readSection V z)

theorem point_coeff (s : Series V r) (z : V) (a : Index r) :
    (pointSeries r z s).coeff a = readSection V z (s.coeff a) := rfl

theorem series_ext {s t : Series V r} (h : ∀ z : V, pointSeries r z s = pointSeries r z t) :
    s = t := by
  refine MvPowerSeries.ext fun a => ?_
  exact readSection_ext fun z => congrArg (MvPowerSeries.coeff a) (h z)

theorem series_regular (s : Series V r) (x : V) :
    JetRegular (addr V) x (fun z => pointSeries r z s) :=
  jet_regular fun a => regular_readSection (s.coeff a) x

/-- Each coefficient is glued separately on all of V. The construction
never intersects an infinite family of neighborhoods of x. -/
theorem realize_series (T : V → PS r (G d))
    (h : ∀ x : V, JetRegular (addr V) x T) :
    ∃ s : Series V r, ∀ z : V, pointSeries r z s = T z := by
  choose f hf using fun a : Index r =>
    realize_section (fun z => (T z).coeff a)
      (fun x => coefficient_regular (addr_cont V) (h x) a)
  exact ⟨f,fun z => MvPowerSeries.ext fun a => hf a z⟩

theorem series_criterion (T : V → PS r (G d)) :
    (∀ x : V, JetRegular (addr V) x T) ↔
    ∃! s : Series V r, ∀ z : V, pointSeries r z s = T z := by
  constructor
  · intro h
    obtain ⟨s,hs⟩ := realize_series T h
    exact ⟨s,hs,fun t ht => series_ext fun z => (ht z).trans (hs z).symm⟩
  · rintro ⟨s,h,_⟩ x
    rw [← funext h]
    exact series_regular s x

def restrictHol (i : W ⟶ V) : HolRing V →+* HolRing W :=
  ((model U).space.presheaf.map i.op).hom

def restrictSeries (r : ℕ) (i : W ⟶ V) : Series V r →+* Series W r :=
  MvPowerSeries.map (restrictHol i)

theorem read_restrict (i : W ⟶ V) (z : W) (s : HolRing V) :
    readSection W z (restrictHol i s) = readSection V ⟨z.val,i.le z.property⟩ s := by
  rw [← chart_germ,← chart_germ]
  exact congrArg (localChart z.val) (germAt_res (R:=model U) i.le z.property s)

theorem point_restrict (s : Series V r) (i : W ⟶ V) (z : W) :
    pointSeries r z (restrictSeries r i s) = pointSeries r ⟨z.val,i.le z.property⟩ s :=
  MvPowerSeries.ext fun a => read_restrict i z (s.coeff a)

end FormalCylinder
end
end ANNS.ChapterIV.JetTopology
