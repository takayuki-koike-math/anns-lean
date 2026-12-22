module

public import ANNSUedaBridge.FormalTransitions

/-! # ANNS IV.6.15, arbitrary dimension. The compatible finite frames of the formal completion -/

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

abbrev Q (J : DefiningIdeal L.object) (n : ℕ) (x : X) :=
  Ring L x ⧸ (J.atPoint x)^(n+1)

abbrev proj (J : DefiningIdeal L.object) (n : ℕ) (x : X) : Ring L x →+* Q J n x :=
  Ideal.Quotient.mk _

/-- A frame consists of a section in each chart of the quotient sheaf on
the support. Its value in every local quotient is a unit. -/
structure Frame (P : Transition L I) (J : DefiningIdeal L.object) (n : ℕ) where
  val : ∀ i (x : X), x ∈ J.support → x ∈ P.U i → (Q J n x)ˣ
  lift : ∀ i (x : X) (_ : x ∈ J.support) (_ : x ∈ P.U i),
    ∃ (V : Opens X) (f : X → ℂ), x ∈ V ∧ ∃ k : V ≤ P.U i, (∀ y ∈ V, L.Good f y) ∧
      ∀ (y : X) (hy : y ∈ J.support) (hv : y ∈ V), proj J n y (germ L y f) = (val i y hy (k hv)).val
  glues : ∀ i j (x : X) (hx : x ∈ J.support) (hi : x ∈ P.U i) (hj : x ∈ P.U j),
    proj J n x (germ L x (P.g i j)) * (val j x hx hj).val = (val i x hx hi).val

def down {m : ℕ} (J : DefiningIdeal L.object) (x : X) (h : m ≤ n) :
    Q J n x →+* Q J m x :=
  Ideal.Quotient.factor (Ideal.pow_le_pow_right (Nat.succ_le_succ h))

theorem down_proj {m : ℕ} (J : DefiningIdeal L.object) (x : X) (h : m ≤ n) (a : Ring L x) :
    down J x h (proj J n x a) = proj J m x a := rfl

structure Completed (P : Transition L I) (J : DefiningIdeal L.object) where
  frame : ∀ n, Frame P J n
  compatible : ∀ (n m : ℕ) (h : m ≤ n) i (x : X) (hx : x ∈ J.support) (hi : x ∈ P.U i),
    down J x h ((frame n).val i x hx hi).val = ((frame m).val i x hx hi).val

def FPLB (J : DefiningIdeal L.object) : Prop :=
  ∀ {I : Type} (P : Transition L I), P.Covers J.support → P.Completed J → P.TrivialNear J.support

end Transition
end FormalPrinciple
end
end ANNS.ChapterIV.JetTopology
