module

public import Oka.ConvexLocalWindow

/-! An exhaustion by compact sets with room for their holomorphic hulls. The initial compact set and its neighborhood are prescribed. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Convexity
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf Cartan
variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
variable {A : Functions X} {B : Functions Y} {C : Functions Z}
variable {U V W : Opens X} {K L : Set X} {x : X} {I : Type} [Fintype I]

theorem exhaust [LocallyCompactSpace X] [SigmaCompactSpace X] (H : Convex A) (hk : IsCompact K) :
    ∃ L : ℕ → Set X, L 0 = K ∧ (∀ n, IsCompact (L n)) ∧
      (∀ n, A.hull (L n) ⊆ interior (L (n+1))) ∧ ∀ x, ∃ n, x ∈ L n := by
  let E := CompactExhaustion.choice X
  let D := {T : Set X // IsCompact T}
  have h (n : ℕ) (T : D) : ∃ W : D, A.hull T.val ∪ E n ⊆ interior W.val := by
    obtain ⟨W,hw,i,_⟩ := exists_compact_between ((H _ T.property).union (E.isCompact n))
      isOpen_univ (subset_univ _)
    exact ⟨⟨W,hw⟩,i⟩
  choose next hn using h
  let L := Nat.rec (motive := fun _ => D) ⟨K,hk⟩ next
  refine ⟨fun n => (L n).val,rfl,fun n => (L n).property,
    fun n _ hy => hn n (L n) (.inl hy),?_⟩
  intro x
  obtain ⟨n,hx⟩ := E.exists_mem x
  exact ⟨n+1,interior_subset (hn n (L n) (.inr hx))⟩

variable [T2Space X] [LocallyCompactSpace X] [SecondCountableTopology X]
variable (a : Atlas A) (H : Convex A)
include a H

theorem chain (hk : IsCompact K) (hu : A.hull K ⊆ U) :
    ∃ E : Chain A, E.U 0 = U ∧ K ⊆ (E.P 0).inner := by
  obtain ⟨L,rfl,hL,h,c⟩ := exhaust H hk
  let R (n : ℕ) : Opens X := ⟨interior (L (n+1)),isOpen_interior⟩
  let V : ℕ → Opens X := fun n => Nat.casesOn (motive := fun _ => Opens X) n U (fun k => R (k+1))
  have hi (n) : A.hull (L n) ⊆ SetLike.coe (V n) := by
    cases n with
    | zero => exact hu
    | succ n => exact h (n+1)
  have inc (n) : L n ⊆ L (n+1) :=
    (A.sub_hull _).trans ((h n).trans interior_subset)
  have make (n) : ∃ P : Window A, P.outer ≤ V n ⊓ R n ∧ L n ⊆ P.inner ∧ P.Reach (V (n+1)) := by
    obtain ⟨W,hw,⟨M⟩⟩ := local_model a H (hL (n+2))
    obtain ⟨P,i,d⟩ := M.choose_piece (V := V n ⊓ R n) (hL n)
      ((inc n).trans ((inc (n+1)).trans hw)) (fun _ hx => ⟨hi n hx,h n hx⟩)
    exact ⟨M.window P,i,d,M.reach P (hL (n+2)) interior_subset hw⟩
  choose P i d r using make
  refine ⟨⟨V,P,fun n => (i n).trans inf_le_left,r,?_,?_⟩,rfl,d 0⟩
  · exact fun n _ hx => d (n+1) (interior_subset (i n hx).2)
  · intro x
    obtain ⟨n,hx⟩ := c x
    exact ⟨n,d n hx⟩
end Oka.Grauert.Convexity
