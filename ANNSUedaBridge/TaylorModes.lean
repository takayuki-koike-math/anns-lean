module

public import ANNSUedaBridge.TaylorSection

/-! # ANNS IV.3.4. Homogeneous endomorphisms of H¹ and their partial sums -/

@[expose] public section
open Set Function TopologicalSpace Filter Topology
namespace ANNS.ChapterIV.JetTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 620000
set_option synthInstance.maxHeartbeats 270000
set_option Elab.async false
open Ueda Ueda.Geometry Ueda.Formal
open ANNS.ChapterIV.SmoothCurve ANNS.ChapterIV.GermCohomology
open Line.InfinitesimalLayer AnalyticGerm FormalCoefficient Logarithmic
open scoped ContDiff Manifold Topology
attribute [local instance] ANNS.ChapterII.OrderedCech.has_ext
variable {X : Type} [TopologicalSpace X] [ChartedSpace (ℂ × ℂ) X]
    [IsManifold 𝓘(ℂ,ℂ × ℂ) ∞ X]
    {C : Set X} {U V : Opens X} {x : X} {m n : ℕ}


open Homogeneous
namespace Dilation
variable (d : Dilation C)
variable {p : C} {W : Set X} {f g : X → ℂ}

variable {A B : Opens C}

def mode (n : ℕ) : (convergent C).HOne →+ (convergent C).HOne :=
  (convergent C).induce (convergent C) (fun p => d.coefficient p n)
    (d.coefficient_regular n)

def modeCycle {I : Type} {U : I → Opens C} (c : Cycle (convergent C) U) (n : ℕ) :=
  c.transform (convergent C) (fun p => d.coefficient p n) (d.coefficient_regular n)

theorem mode_cycle {I : Type} {U : I → Opens C} (c : Cycle (convergent C) U) (n : ℕ) :
    d.mode n c.cohomology = (d.modeCycle c n).cohomology :=
  (c.transformed (convergent C) (fun p => d.coefficient p n) (d.coefficient_regular n)).symm

namespace Split
variable {d} (s : d.Split)

def part {I : Type} {U : I → Opens C} (c : Cycle (convergent C) U) (n : ℕ) :=
  (c.transform (jets C n) (Logarithmic.projection n) (projects n)).transform
    (convergent C) (fun p => s.taylor p n) (s.regular n)

theorem part_class {I : Type} {U : I → Opens C} (c : Cycle (convergent C) U) (n : ℕ) :
    (s.part c n).cohomology = s.extend n (restriction C n c.cohomology) := by
  let b := c.transform (jets C n) (Logarithmic.projection n) (projects n)
  have hb : b.cohomology = restriction C n c.cohomology :=
    c.transformed _ (Logarithmic.projection n) (projects n)
  rw [← hb]
  exact b.transformed _ (fun p => s.taylor p n) (s.regular n)

theorem partial_sum (x : (convergent C).HOne) (n : ℕ) :
    s.extend n (restriction C n x) = ∑ k ∈ Finset.range (n+1),d.mode k x := by
  obtain ⟨I,U,c,rfl⟩ := Cycle.represents x
  rw [← s.part_class]
  induction n with
  | zero =>
    rw [Finset.sum_range_one,d.mode_cycle]
    apply Cycle.class_refine _ _ ⟨id,fun _ => le_rfl⟩
    intro i j p hi hj
    exact (s.taylor_mk p 0 (c.val i j p hi hj)).trans (Finset.sum_range_one _)
  | succ n ih =>
    rw [Finset.sum_range_succ,← ih,d.mode_cycle]
    apply Cycle.class_sum _ _ _ ⟨id,fun _ => le_rfl⟩ ⟨id,fun _ => le_rfl⟩
    intro i j p hi hj
    exact Finset.sum_range_succ (fun k => d.coefficient p k (c.val i j p hi hj)) (n+1)

end Split
end Dilation
end
end ANNS.ChapterIV.JetTopology
