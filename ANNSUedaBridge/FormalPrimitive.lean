module

public import ANNSUedaBridge.FormalResidual

/-! # ANNS IV.6.15, arbitrary dimension. Solving the scalar equation on the entire sublevel -/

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

open CategoryTheory Opposite
open ANNS.ChapterII Ringed ANNS.ChapterIII ComplexGeometry AnalyticGeometry
open Coherence ThickModel QuotientCoherence
open scoped Classical
open RossiTest
namespace FormalPrinciple
variable {X : Type} [TopologicalSpace X] {L : ComplexGeometry.Atlas X}
    {x : X} {f g : X → ℂ} {U V : Opens X} {Z : Set X} {n : ℕ}

variable {I K : Type} {J : DefiningIdeal L.object}

namespace Transition
variable {P : Transition L I}

open OrderedCech OrderedCech.Comparison
attribute [local instance] has_ext
variable {F : Completed P J} {S : Normalization (F.frame 0) K} {W : Opens X}

namespace Window
variable (S : Normalization (F.frame 0) K) (n : ℕ) (W : Opens X)

/-- The scalar equation is solved on the entire sublevel, even though the
initial jet frame may have representatives only near its support. -/
theorem primitive (h : IsComplexSpace (surface L W)) (w : W ≤ S.region)
    (inj : Injective (Rossi.restriction h (Subtype.val ⁻¹' J.support)
      (scalars (surface L W)) (n+1) 1)) :
    ∃ b : OrderedCech.Comparison.A (O (surface L W)) (patches S n W) 0,
      d (O (surface L W)) (patches S n W) 0 b = edges S n W := by
  refine solve h (J.closed.preimage continuous_subtypeVal) inj (total w n)
    (edges S n W) (cocycle S n W) (correction S n W) ?_
  intro t p hp k
  exact function_power (residual S n W t) (err_good S n W t)
    (err_eval S n W t) ⟨p,k⟩ (err_germ S n W t ⟨p,k⟩ hp) rfl

abbrev Potential := OrderedCech.Comparison.A (O (surface L W)) (patches S n W) 0

def scalar (b : Potential S n W) (i : Window S n W) : X → ℂ :=
  ComplexGeometry.Atlas.extend (outside (V:=i.B) (L:=L) (vertex b i))

theorem scalar_good (b : Potential S n W) (i : Window S n W) (hx : x ∈ spread i.B) :
    L.Good (scalar S n W b i) x :=
  ComplexGeometry.Atlas.extend_good _ hx

theorem scalar_at (b : Potential S n W) (i : Window S n W) (y : W) (hy : y ∈ i.B) :
    scalar S n W b i y.val = pt L (V:=i.B) ⟨y,hy⟩ (vertex b i) :=
  (ComplexGeometry.Atlas.extend_eq (outside (V:=i.B) (L:=L) (vertex b i))
    ⟨y.val,⟨y,hy,rfl⟩⟩).trans (outside_pt (V:=i.B) (L:=L) (vertex b i) ⟨y,hy⟩)

end Window
end Transition
end FormalPrinciple
end
end ANNS.ChapterIV.JetTopology
