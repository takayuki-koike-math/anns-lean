module

public import ANNS.ChapterIII.PshHolomorphicMap

/-! # ANNS III.2.87. Transporting all extension conditions across pointwise identical systems of section functions. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1350000
set_option synthInstance.maxHeartbeats 210000
namespace ANNS.ChapterIII.Plurisubharmonic.Space

open ANNS.OneVariable Real Metric MeasureTheory Filter Set
open scoped Topology ContDiff Classical

open ComplexTangent TopologicalSpace CategoryTheory
open Oka.Stein Oka.Grauert Oka.Transfer

variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    {A : Functions X} {B : Functions Y} {C : Functions Z} {x : X} {y : Y}
    {n m k : ℕ} {D : Type} {u : X → D} {U V : Opens X} {f : TopCat.of X ⟶ TopCat.of Y}

def Realizes (A B : Functions X) : Prop :=
  ∀ (V : Opens X) (s : Coeff A.R V), ∃ t : Coeff B.R V, ∀ z : V,B.ev z t = A.ev z s

structure SameFunctions (A B : Functions X) : Prop where
  toRight : Realizes A B
  toLeft : Realizes B A

namespace SameFunctions

variable {B C : Functions X}

theorem symm (e : SameFunctions A B) : SameFunctions B A := ⟨e.toLeft,e.toRight⟩

theorem trans (e : SameFunctions A B) (d : SameFunctions B C) : SameFunctions A C := by
  have t {L M N : Functions X} (a : Realizes L M) (b : Realizes M N) : Realizes L N := by
    intro V s
    obtain ⟨s',hs⟩ := a V s
    obtain ⟨t,ht⟩ := b V s'
    exact ⟨t,fun z ↦ (ht z).trans (hs z)⟩
  exact ⟨t e.toRight d.toRight,t d.toLeft e.toLeft⟩

def patch (e : SameFunctions A B) (a : Patch A x) : Patch B x where
  base := a.base
  mem := a.mem
  dim := a.dim
  j := a.j
  pres := by
    refine ⟨a.pres.embedding,a.pres.analytic,?_,?_⟩
    · intro V g hg
      obtain ⟨s,hs⟩ := a.pres.pull V g hg
      obtain ⟨t,ht⟩ := e.toRight (Open.up a.base V) s
      exact ⟨t,fun z ↦ (ht ⟨z.val.val,z.val,z.property,rfl⟩).trans (hs z)⟩
    intro p V hp t
    obtain ⟨s,hs⟩ := e.toLeft (Open.up a.base V) t
    obtain ⟨g,hg,he⟩ := a.pres.localRep p V hp s
    refine ⟨g,hg,?_⟩
    filter_upwards [he] with z hz
    exact fun h ↦ (hs ⟨z.val,z,h,rfl⟩).symm.trans (hz h)

theorem iff_at (e : SameFunctions A B) {P : Condition D} :
    Extends A P u x ↔ Extends B P u x :=
  ⟨fun ⟨a,h⟩ ↦ ⟨e.patch a,h⟩,fun ⟨b,h⟩ ↦ ⟨e.symm.patch b,h⟩⟩

theorem iff_on (e : SameFunctions A B) {P : Condition D} {S : Set X} :
    HasOn A P u S ↔ HasOn B P u S :=
  ⟨fun h _ hx ↦ e.iff_at.mp (h _ hx),fun h _ hx ↦ e.iff_at.mpr (h _ hx)⟩

end SameFunctions

end ANNS.ChapterIII.Plurisubharmonic.Space
