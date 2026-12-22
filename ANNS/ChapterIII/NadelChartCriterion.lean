module

public import ANNS.ChapterIII.NadelFromFrame

/-! # ANNS III.2.135. Equality of the coordinate and field definitions of the weighted complex -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
namespace ANNS.ChapterIII.ComplexGeometry

open AlgebraicGeometry ANNS.ChapterII ANNS.ChapterII.Ringed ComplexTangent Filter Set
open scoped Topology Manifold ContDiff Classical

variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    {n m k : ℕ}

namespace HolBundle

open Atlas Function Matrix Bundle GeometricDescent
open scoped CousinData.Vector Bundle

variable {A : Atlas X} {x : X} {r s t : ℕ}

variable {V : X → Type} [∀ x, AddCommGroup (V x)] [∀ x, Module ℂ (V x)]
    [TopologicalSpace (TotalSpace (H 1) V)]

namespace Presentation

variable (P : Presentation A V 1)

open Bidegree Bidegree.WithFrame
open scoped TensorProduct

variable {U T R : Opens X} {p q : ℕ}

open Bidegree.WithFrame.Connection Bidegree.FiberHodge OneOne
open scoped ComplexOrder ComplexConjugate

variable {P} {b : A.Pure n} (g : Fundamental.Metric b)

namespace Hodge

namespace Nadel

open MeasureTheory HodgeVolume
open scoped InnerProductSpace

variable (h : P.Metric)
set_option backward.defeqAttrib.useBackward true

variable (k l : P.Metric)
set_option maxRecDepth 4096


open Multiplier.Growth Plurisubharmonic Plurisubharmonic.Representation
variable {s : P.SingularMetric} {φ ε : X → ℝ} {χ : ℝ → ℝ}

variable [MeasurableSpace X] [BorelSpace X] [SigmaCompactSpace X] [T2Space X]
    {v : X → ℝ} {w : ∀ x,Fibre g h n (q+1) x}
open L2Existence
open scoped LinearPMap

open DisplayProbe
open LocalDolbeault Positivity TensorProduct
variable {S : Set X} {a : ℕ → P.Metric} {f : ∀ x,Fibre g h p q x}


variable {w' : ∀ x,Fibre g h p q x}
open scoped ENNReal


open _root_.ANNS.ChapterIII.ComplexGeometry.Multiplier
variable {C D : X → ℂ} {d : P.Display}


open Plurisubharmonic.PotentialCurrent LocalDolbeault.Patching
open AnalyticGeometry.Integration.Restriction


variable {T : P.CurrentForm U p q} (ha : IncreasesTo g a s)
include ha

theorem weighted_iff_framed :
    Weighted g h s T ↔ ∀ x ∈ U, ∃ (d : P.Display) (i : d.base ≤ U),
      x ∈ d.base ∧ Framed s d p q (T.val ⟨d,i⟩) := by
  constructor
  · intro ht x hx
    obtain ⟨W,j,f,hw,hf,hm,hT⟩ := ht x hx
    obtain ⟨d,hd⟩ := inside P hw
    exact ⟨d.val,d.property.trans j,hd,frame_of_represents g h ha
      ⟨hf,hm⟩ hT d.val d.property⟩
  · intro ht x hx
    obtain ⟨d,i,hy,hT⟩ := ht x hx
    exact weight_near_of_framed g h ha hy i hT

theorem graph_iff_framed :
    T ∈ graphSpace g h ha U p q ↔
      ∀ x ∈ U, ∃ (d : P.Display) (i : d.base ≤ U), x ∈ d.base ∧
        Framed s d p q (T.val ⟨d,i⟩) ∧ Framed s d p (q+1) (dbarColumn (T.val ⟨d,i⟩)) := by
  constructor
  · intro ht x hx
    obtain ⟨W,j,f,hw,hf,hm,hT⟩ := ht.1 x hx
    obtain ⟨W',j',w,hw',hf',hm',hT'⟩ := ht.2 x hx
    obtain ⟨d,hd⟩ := inside P (show x ∈ (W ⊓ W' : Opens X) from ⟨hw,hw'⟩)
    have e := d.property.trans (show W ⊓ W' ≤ W from inf_le_left)
    have e' := d.property.trans (show W ⊓ W' ≤ W' from inf_le_right)
    exact ⟨d.val,e.trans j,hd,
      frame_of_represents g h ha ⟨hf,hm⟩ hT d.val e,
      frame_of_represents g h ha ⟨hf',hm'⟩ hT' d.val e'⟩
  intro ht
  constructor
  · apply (weighted_iff_framed g h ha).mpr
    intro x hx
    obtain ⟨d,i,hx',he,_⟩ := ht x hx
    exact ⟨d,i,hx',he⟩
  · apply (weighted_iff_framed g h ha).mpr
    intro x hx
    obtain ⟨d,i,hx',_,he⟩ := ht x hx
    exact ⟨d,i,hx',he⟩


end Nadel

end Hodge

end Presentation

end HolBundle

end ANNS.ChapterIII.ComplexGeometry
