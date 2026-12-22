module

public import ANNSUedaBridge.AdicPlaneModel

/-! # ANNS IV.2.20. Translation of holomorphic germs at each point to the fixed analytic local ring -/

@[expose] public section
open Set Function TopologicalSpace Filter Topology
namespace ANNS.ChapterIV.JetTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1760000
set_option synthInstance.maxHeartbeats 270000
set_option Elab.async false

open CategoryTheory Opposite AlgebraicGeometry
open ANNS.ChapterII Ringed ANNS.ChapterIII ComplexGeometry AnalyticGeometry
open Coherence QuotientCoherence
open scoped Classical
namespace Cylinder.Plane
open FormalPrinciple.Change

open Oka (HolGerm)
variable {U V : Opens E} {p : E}

theorem translate (p : E) : Tendsto (fun q : E => q+p) (𝓝 0) (𝓝 p) := by
  simpa only [id_eq,zero_add] using (continuousAt_id.add_const p).tendsto (x:=(0:E))

theorem regular (s : atlas.Ring U) (h : p ∈ U) : AnalyticAt ℂ (Atlas.extend s) p :=
  good.mp (Atlas.extend_good s h)

theorem section_value (s : atlas.Ring U) (h : p ∈ U) : Atlas.extend s p = s.val ⟨p,h⟩ :=
  Atlas.extend_eq s ⟨p,h⟩

def read (h : p ∈ U) : atlas.Ring U →+* Ambient where
  toFun s := Oka.germAt (Atlas.extend s) p (regular s h)
  map_zero' := by
    apply Subtype.ext
    apply Germ.coe_eq.mpr
    filter_upwards [(translate p).eventually (U.isOpen.mem_nhds h)] with z hz
    exact section_value (0 : atlas.Ring U) hz
  map_one' := by
    apply Subtype.ext
    apply Germ.coe_eq.mpr
    filter_upwards [(translate p).eventually (U.isOpen.mem_nhds h)] with z hz
    exact section_value (1 : atlas.Ring U) hz
  map_add' a b := by
    apply Subtype.ext
    apply Germ.coe_eq.mpr
    filter_upwards [(translate p).eventually (U.isOpen.mem_nhds h)] with z hz
    exact (section_value (a+b) hz).trans (congrArg₂ (· + ·)
      (section_value a hz) (section_value b hz)).symm
  map_mul' a b := by
    apply Subtype.ext
    apply Germ.coe_eq.mpr
    filter_upwards [(translate p).eventually (U.isOpen.mem_nhds h)] with z hz
    exact (section_value (a*b) hz).trans (congrArg₂ (· * ·)
      (section_value a hz) (section_value b hz)).symm

def atPoint (p : E) : Evaluation R.space.presheaf p Ambient where
  read _ h := read h
  comp := by
    intro U V i h a
    refine Oka.germAt_congr (regular (U:=V) (R.space.presheaf.map i.op a) h)
      (regular (U:=U) a (i.le h)) ?_
    filter_upwards [V.isOpen.mem_nhds h] with z hz
    exact (section_value (U:=V) (R.space.presheaf.map i.op a) hz).trans (section_value (U:=U) a (i.le hz)).symm

theorem at_germ (h : p ∈ U) (s : atlas.Ring U) :
    (atPoint p).hom (germAt R h s) = read h s := (atPoint p).formula h s

end Cylinder.Plane
end
end ANNS.ChapterIV.JetTopology
