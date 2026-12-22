module

public import ANNSUedaBridge.JetSteinLeray

/-! # ANNS IV.2.28. Compatible representatives on a fixed Leray cover. -/

@[expose] public section
open Set Function TopologicalSpace Filter Topology
namespace ANNS.ChapterIV.JetTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 620000
set_option synthInstance.maxHeartbeats 160000
set_option Elab.async false

open Ueda Ueda.Geometry Ueda.Formal CategoryTheory Opposite
open ANNS.ChapterIV.SmoothCurve ANNS.ChapterIV.GermCohomology
open Line.InfinitesimalLayer AnalyticGerm FormalCoefficient Logarithmic
open scoped ContDiff Manifold Topology
attribute [local instance] ANNS.ChapterII.OrderedCech.has_ext
variable {X : Type} [TopologicalSpace X] [ChartedSpace (ℂ × ℂ) X]
    [IsManifold 𝓘(ℂ,ℂ × ℂ) ∞ X] {C : Set X} {U V : Opens C} {m n k : ℕ}
namespace JetSystem

variable {I : Type} {T : I → Opens C}

open ANNS.ChapterII.OrderedCech ANNS.ChapterII.OrderedCech.Comparison
open ANNS.ChapterIII.SectionTopology
open Oka.Grauert
open scoped Center.Layer

variable [T2Space X] (hr : ReducedAnalyticCurve C) (hc : IsCompact C)

variable (hs : ∀ i,SteinOpen (Center.functions C) (T i))
include hr hc hs

/-- Lift a prescribed representative of the lower class, leaving the given
derived class of the upper representative unchanged. -/
theorem lift_cycle (c : Cycle (jets C n) T) (x : (jets C (n+1)).HOne)
    (h : transition C (Nat.le_succ n) x = c.cohomology) :
    ∃ a : Cycle (jets C (n+1)) T,a.cohomology = x ∧
      ∀ i j p (hi : p ∈ T i) (hj : p ∈ T j),
        cut p (Nat.le_succ n) (a.val i j p hi hj) = c.val i j p hi hj := by
  obtain ⟨v,hv⟩ := represent hr hc c.total hs x
  let f (p : C) := cut p (Nat.le_succ n)
  let w := v.transform (jets C n) f (regular_cut (Nat.le_succ n))
  have hw : w.cohomology = transition C (Nat.le_succ n) v.cohomology :=
    v.transformed _ _ _
  have he : c.cohomology = w.cohomology := by rw [hw,hv,h]
  obtain ⟨b,hb⟩ := (c.eq_iff w c.total Cycle.direct Cycle.direct).mp he
  choose a ha using fun i => lift_stein hr hc (hs i) (b i)
  refine ⟨v.adjust a,(v.adjust_class a).trans hv,?_⟩
  intro i j p hi hj
  have e : c.val i j p hi hj - f p (v.val i j p hi hj) =
      (b j).val ⟨p,hj⟩ - (b i).val ⟨p,hi⟩ := hb i j p hi hj
  change cut p (Nat.le_succ n)
    (v.val i j p hi hj + (a j).val ⟨p,hj⟩ - (a i).val ⟨p,hi⟩) = _
  rw [map_sub,map_add,ha j ⟨p,hj⟩,ha i ⟨p,hi⟩,add_sub_assoc,← e]
  exact add_sub_cancel _ _

theorem tower (ht : iSup T = ⊤) (x : ∀ n,(jets C n).HOne)
    (h : ∀ n,transition C (Nat.le_succ n) (x (n+1)) = x n) :
    ∃ a : ∀ n,Cycle (jets C n) T,(∀ n,(a n).cohomology = x n) ∧
      ∀ m n (l : m ≤ n) i j p (hi : p ∈ T i) (hj : p ∈ T j),
        cut p l ((a n).val i j p hi hj) = (a m).val i j p hi hj := by
  let Z (n : ℕ) := {v : Cycle (jets C n) T // v.cohomology = x n}
  have start : Nonempty (Z 0) := nonempty_subtype.mpr (represent hr hc ht hs (x 0))
  have step (n : ℕ) (z : Z n) := lift_cycle hr hc hs z.val (x (n+1)) ((h n).trans z.property.symm)
  let a : ∀ n,Z n := Nat.rec (Classical.choice start) fun n z =>
    ⟨(step n z).choose,(step n z).choose_spec.1⟩
  have e (n : ℕ) (i j : I) (p : C) (hi : p ∈ T i) (hj : p ∈ T j) :
      cut p (Nat.le_succ n) ((a (n+1)).val.val i j p hi hj) = (a n).val.val i j p hi hj :=
    (step n (a n)).choose_spec.2 i j p hi hj
  refine ⟨fun n => (a n).val,fun n => (a n).property,?_⟩
  intro m n l i j p hi hj
  induction l with
  | refl => exact cut_refl _ _
  | @step n l ih => rw [← cut_comp p l (Nat.le_succ n),e,ih]

end JetSystem
end
end ANNS.ChapterIV.JetTopology
