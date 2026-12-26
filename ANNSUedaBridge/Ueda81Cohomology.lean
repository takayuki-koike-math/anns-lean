module

public import ANNSUedaBridge.Ueda81Overlap

/-! # ANNS IV.8.1. The obstruction of a morphism, independent of every choice of local lifts. -/

@[expose] public section
open Set Filter Function CategoryTheory
open scoped Topology Manifold ContDiff
open Ueda Ueda.Geometry Ueda.Formal TopologicalSpace
namespace ANNS.ChapterIV.SmoothCurve
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 240000
set_option maxRecDepth 4820
set_option Elab.async false
variable {X : Type} [TopologicalSpace X] [ChartedSpace (ℂ × ℂ) X]
  [IsManifold 𝓘(ℂ, ℂ × ℂ) ∞ X] {C : Set X} {p : X}

open ANNS.ChapterIV.GermCohomology Line.InfinitesimalLayer
variable {J K I : Type} {Ω Ψ : Set X} {m n : ℕ}
    {A : System C J Ω} {B : System C K Ψ} {ι : K → J}

namespace System

namespace FlatData

variable [T2Space X] {D : FlatData C J} (hs : Smooth C) (hc : IsCompact C)
    (s : D.DefiningJet n)

/-- The intrinsic coefficient group for the rank-one comparison. At every
realization it is canonically identified with H¹ of the µ-th conormal power.
The formula quantifies over arbitrary covers and arbitrary representatives. -/
def Computes (s : D.DefiningJet n) (h : interior C = ∅) (u : (degree C n).HOne) : Prop :=
  ∀ {K : Type} {Ψ : Set X} (B : System C K Ψ) (ι : K → J)
    (e : Represents s B ι),
    u = Power.comparison B h (e.order.mono (Nat.succ_pos _)) n (uedaClass h e.order)

theorem computes_exists : ∃ u : (degree C n).HOne, Computes s (empty hs hc) u := by
  obtain ⟨_,_,_,_,e,full⟩ := full_exists hs hc s
  refine ⟨-uedaObs (empty hs hc) e.order,?_⟩
  intro K Ψ B ι a
  rw [class_in_layer,full.equal hs hc e a]

theorem Computes.unique {u v : (degree C n).HOne}
    {s : D.DefiningJet n} (a : Computes s (empty hs hc) u) (b : Computes s (empty hs hc) v) :
    u = v := by
  obtain ⟨_,B,ι,e⟩ := exists_representation hs hc s
  exact (a B ι e).trans (b B ι e).symm

theorem Computes.zero_iff {u : (degree C n).HOne}
    {s : D.DefiningJet n} (a : Computes s (empty hs hc) u) :
    u = 0 ↔ s.Lifts := by
  obtain ⟨_,B,ι,e⟩ := exists_representation hs hc s
  rw [a B ι e,class_in_layer,neg_eq_zero,obstruction_zero_iff_step]
  exact (e.lift_iff hs hc).symm

/-- The obstruction depends only on the given map into the quotient sheaf. -/
def obstruction (hs : Smooth C) (hc : IsCompact C) (s : D.DefiningJet n) :
    (degree C n).HOne := (computes_exists hs hc s).choose

theorem obstruction_eq {s : D.DefiningJet n} (e : Represents s B ι) :
    obstruction hs hc s =
      Power.comparison B (empty hs hc) (e.order.mono (Nat.succ_pos _)) n
        (uedaClass (empty hs hc) e.order) :=
  (computes_exists hs hc s).choose_spec B ι e

theorem obstruction_zero_iff : obstruction hs hc s = 0 ↔ s.Lifts :=
  Computes.zero_iff hs hc (computes_exists hs hc s).choose_spec

/-- IV.8.1 with prescribed unitary comparison, starting from the images
of the flat frames in J / J^(µ+1), without any chosen holomorphic lifts. -/
theorem proposition_8_1 :
    ∃! u : (degree C n).HOne, Computes s (empty hs hc) u ∧ (u = 0 ↔ s.Lifts) := by
  have a : Computes s (empty hs hc) (obstruction hs hc s) := (computes_exists hs hc s).choose_spec
  refine ⟨obstruction hs hc s,⟨a,obstruction_zero_iff hs hc s⟩,?_⟩
  intro v hv
  exact Computes.unique hs hc hv.1 a

end FlatData

end System

end
end ANNS.ChapterIV.SmoothCurve
