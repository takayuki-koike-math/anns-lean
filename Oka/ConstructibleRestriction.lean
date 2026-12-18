module

public import Oka.ConstructibleBoolean

/-! Boolean combinations on a specified set, with a common global analytic formula allowed to depend on the compact set. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.AnalyticSpace.Constructible
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 210000
open Transfer Stein AnalyticSheaf AnalyticSpace AnalyticSets AnalyticDimension FibreDimension
variable {X Y Z W : AnalyticSpace} {E F L K S T : Set X} {D U : Set Y}
variable {f : X ⟶ Y} {n d q : ℕ}

def On (X : AnalyticSpace) (E K : Set X) : Prop :=
  ∃ A, Formula X A ∧ ∀ x ∈ K, x ∈ E ↔ x ∈ A

def OnCompacts (X : AnalyticSpace) (E : Set X) : Prop :=
  ∀ ⦃K : Set X⦄, IsCompact K → On X E K

theorem Formula.on (a : Formula X E) (K : Set X) : On X E K :=
  ⟨E,a,fun _ _ => Iff.rfl⟩

theorem On.mono (a : On X E K) (i : L ⊆ K) : On X E L := by
  obtain ⟨A,h,t⟩ := a
  exact ⟨A,h,fun _ v => t _ (i v)⟩

theorem On.congr (a : On X E K) (v : ∀ x ∈ K, x ∈ E ↔ x ∈ F) : On X F K := by
  obtain ⟨A,h,t⟩ := a
  exact ⟨A,h,fun x u => (v x u).symm.trans (t x u)⟩

theorem On.union (a : On X E K) (b : On X F K) : On X (E ∪ F) K := by
  obtain ⟨A,h,t⟩ := a
  obtain ⟨B,l,u⟩ := b
  exact ⟨_,h.union l,fun x i => or_congr (t x i) (u x i)⟩

theorem On.inter (a : On X E K) (b : On X F K) : On X (E ∩ F) K := by
  obtain ⟨A,h,t⟩ := a
  obtain ⟨B,l,u⟩ := b
  exact ⟨_,h.inter l,fun x i => and_congr (t x i) (u x i)⟩

theorem On.compl (a : On X E K) : On X Eᶜ K := by
  obtain ⟨A,h,t⟩ := a
  exact ⟨_,h.compl,fun x i => not_congr (t x i)⟩

theorem On.diff (a : On X E K) (b : On X F K) : On X (E \ F) K :=
  a.inter b.compl

theorem On.empty (X : AnalyticSpace) (K : Set X) : On X ∅ K :=
  (of_analytic (AnalyticSets.empty X.A)).on K

theorem On.finite_union {G : Set (Set X)} (s : G.Finite) (t : ∀ E ∈ G, On X E K) :
    On X (⋃₀ G) K := by
  induction G,s using Set.Finite.induction_on with
  | empty => rw [sUnion_empty]; exact On.empty X K
  | @insert A G _ _ ih =>
    rw [sUnion_insert]
    exact (t A (mem_insert _ _)).union (ih fun _ h => t _ (mem_insert_of_mem _ h))

theorem On.finite_inter {ι : Type} {A : Set ι} (s : A.Finite)
    (G : ι → Set X) (t : ∀ i ∈ A, On X (G i) K) :
    On X {x | ∀ i ∈ A, x ∈ G i} K := by
  induction A,s using Set.Finite.induction_on with
  | empty =>
    apply ((of_analytic (analytic_univ X.A)).on K).congr
    exact fun _ _ => ⟨fun _ _ e => e.elim,fun _ => trivial⟩
  | @insert i A _ _ ih =>
    have a := (t i (mem_insert _ _)).inter (ih fun _ h => t _ (mem_insert_of_mem _ h))
    exact a.congr (fun _ _ => by simp only [mem_inter_iff,mem_ofPred_eq,Set.forall_mem_insert])
end Oka.Grauert.AnalyticSpace.Constructible
