module

public import ANNSUedaBridge.TaylorRegular

/-! # ANNS IV.3.4. Finite-order H¹ is split by polynomial extension -/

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


/-- Extend a first cohomology class of the nth thickening polynomially. -/
def extend (n : ℕ) : (jets C n).HOne →+ (convergent C).HOne :=
  (jets C n).induce (convergent C) (fun p => s.taylor p n) (s.regular n)

theorem restrict_extend (n : ℕ) (a : (jets C n).HOne) :
    restriction C n (s.extend n a) = a := by
  obtain ⟨I,V,c,rfl⟩ := Cycle.represents a
  unfold extend Logarithmic.restriction
  let f := fun p : C => s.taylor p n
  rw [c.induce (c.transform (convergent C) f (s.regular n)) (fun p => s.taylor p n)
    (s.regular n) (fun _ _ _ _ _ => rfl)]
  exact (c.transform (convergent C) f (s.regular n)).induce c
    (Logarithmic.projection n) (projects n) (fun i j p hi hj =>
      s.rightInverse p n (c.val i j p hi hj))

include s in
theorem surjective (n : ℕ) : Surjective (restriction C n) :=
  fun a => ⟨s.extend n a,s.restrict_extend n a⟩

end Split
end Dilation
end
end ANNS.ChapterIV.JetTopology
