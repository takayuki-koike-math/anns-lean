module

public import ANNSUedaBridge.FormalExponential

/-! # ANNS IV.6.15, arbitrary dimension. Transition functions for an arbitrary rank-one atlas -/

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

/-- Local frames on an open neighborhood, with the convention sᵢ = gᵢⱼ sⱼ.
Neither the cover nor the transition functions are required to be finite or flat. -/
structure Transition (L : ComplexGeometry.Atlas X) (I : Type) where
  U : I → Opens X
  g : I → I → X → ℂ
  hol : ∀ i j x,x ∈ U i → x ∈ U j → L.Good (g i j) x
  ne : ∀ i j x,x ∈ U i → x ∈ U j → g i j x ≠ 0
  law : ∀ i j k x,x ∈ U i → x ∈ U j → x ∈ U k → g i j x * g j k x = g i k x

namespace Transition
variable (P : Transition L I)

def Covers (Z : Set X) : Prop := ∀ x ∈ Z,∃ i,x ∈ P.U i

/-- A nowhere zero holomorphic frame expressed on a refinement whose union
contains the whole center. -/
def TrivialNear (Z : Set X) : Prop :=
  ∃ (K : Type) (D : K → Opens X) (a : K → I) (b : K → X → ℂ),
    (∀ x ∈ Z,∃ i,x ∈ D i) ∧ (∀ i,D i ≤ P.U (a i)) ∧
    (∀ i x,x ∈ D i → L.Good (b i) x ∧ b i x ≠ 0) ∧
    ∀ i j x,x ∈ D i → x ∈ D j → P.g (a i) (a j) x * b j x = b i x

theorem self (i : I) (hx : x ∈ P.U i) : P.g i i x = 1 :=
  mul_right_cancel₀ (P.ne i i x hx hx) ((P.law i i i x hx hx hx).trans (one_mul _).symm)

theorem on_patch (i : I) (h : Z ⊆ P.U i) : P.TrivialNear Z :=
  ⟨Unit,fun _ => P.U i,fun _ => i,fun _ => 1,
    fun _ k => ⟨(),h k⟩,fun _ => le_rfl,
    fun _ _ _ => ⟨analyticAt_const,one_ne_zero⟩,
    fun _ _ _ k _ => by rw [P.self _ k,one_mul]⟩

/-- IV.6.4, without compactness, countability or dimension assumptions. -/
theorem at_point (h : P.Covers {x}) : P.TrivialNear {x} := by
  obtain ⟨i,k⟩ := h x rfl
  exact P.on_patch i (singleton_subset_iff.mpr k)

theorem trivial_on_opens {Z : Set X} (h : P.Covers Z) (b : I → X → ℂ)
    (k : ∀ i x,x ∈ P.U i → L.Good (b i) x ∧ b i x ≠ 0)
    (t : ∀ i j x,x ∈ P.U i → x ∈ P.U j → P.g i j x * b j x = b i x) :
    P.TrivialNear Z :=
  ⟨I,P.U,id,b,h,fun _ => le_rfl,k,t⟩

end Transition
end FormalPrinciple
end
end ANNS.ChapterIV.JetTopology
