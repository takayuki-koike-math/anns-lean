module

public import ANNSUedaBridge.FormalPrimitive

/-! # ANNS IV.6.15, arbitrary dimension. The actual holomorphic units on the neighborhood -/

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

variable (b : Potential S n W) (hb : d (O (surface L W)) (patches S n W) 0 b = edges S n W)

include hb in
theorem scalar_difference (i j : Window S n W) (hi : x ∈ spread i.B) (hj : x ∈ spread j.B) :
    S.edge i.idx j.idx x = scalar S n W b j x - scalar S n W b i x := by
  let y : W := ⟨x,spread_le hi⟩
  have yi : y ∈ i.B := (spread_iff y).mp hi
  have yj : y ∈ j.B := (spread_iff y).mp hj
  have hy : y ∈ part S n W ![i,j] := by
    intro a
    fin_cases a
    · exact yi
    · exact yj
  have k := delta_pt b ![i,j] ⟨y,hy⟩
  rw [hb,value] at k
  exact k.trans (congrArg₂ (· - ·) (scalar_at S n W b j y yj).symm (scalar_at S n W b i y yi).symm)

theorem contained (i : Window S n W) : spread i.B ≤ (S.rep i.idx).V := by
  rintro _ ⟨p,h,rfl⟩
  exact i.sub p h

def frame (i : Window S n W) : X → ℂ :=
  (S.rep i.idx).f / (Complex.exp ∘ scalar S n W b i)

theorem frame_hol (i : Window S n W) (hx : x ∈ spread i.B) :
    L.Good (frame S n W b i) x ∧ frame S n W b i x ≠ 0 :=
  ⟨good_div ((S.rep i.idx).hol _ (contained S n W i hx))
    (good_exp (scalar_good S n W b i hx)) (Complex.exp_ne_zero _),
   div_ne_zero ((S.rep i.idx).ne _ (contained S n W i hx)) (Complex.exp_ne_zero _)⟩

end Window
end Transition
end FormalPrinciple
end
end ANNS.ChapterIV.JetTopology
