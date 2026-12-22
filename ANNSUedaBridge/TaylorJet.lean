module

public import ANNSUedaBridge.TaylorRemainder

/-! # ANNS IV.3.4. An additive Taylor section on the quotient stalk -/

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

namespace Split
variable {d} (s : d.Split)


def taylor (p : C) (n : ℕ) : R p n →+ Stalk p.val :=
  let T : Stalk p.val →+ Stalk p.val :=
    { toFun := fun a => ∑ k ∈ Finset.range (n+1),d.coefficient p k a
      map_zero' := by simp
      map_add' := by intro a b; simp only [map_add,Finset.sum_add_distrib] }
  QuotientAddGroup.lift (ideal C p.val ^ (n+1)).toAddSubgroup T (by
    intro a ha
    change (∑ k ∈ Finset.range (n+1),d.coefficient p k a) = 0
    apply Finset.sum_eq_zero
    intro k hk
    exact s.weight_kills p k a (Ideal.pow_le_pow_right (Finset.mem_range.mp hk) ha))

theorem taylor_mk (p : C) (n : ℕ) (a : Stalk p.val) :
    s.taylor p n (Logarithmic.projection n p a) =
      ∑ k ∈ Finset.range (n+1),d.coefficient p k a := rfl

theorem rightInverse (p : C) (n : ℕ) : RightInverse (s.taylor p n) (Logarithmic.projection n p) := by
  intro a
  obtain ⟨b,rfl⟩ := Ideal.Quotient.mk_surjective a
  change Logarithmic.projection n p (s.taylor p n (Logarithmic.projection n p b)) = Logarithmic.projection n p b
  rw [s.taylor_mk]
  exact (Ideal.Quotient.eq.mpr (s.expansion_mod p n b)).symm

end Split
end Dilation
end
end ANNS.ChapterIV.JetTopology
