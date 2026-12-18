module

public import Oka.FibreDimensionDirect

/-! An irreducible component through the point detects every local fibre dimension threshold. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.AnalyticSpace.FibreDimension
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf AnalyticSpace StalkRing RegularSequence AnalyticDimension AnalyticSets
variable {X Y Z : AnalyticSpace} {I J : Type} [Fintype I] [Fintype J]
variable {W : AnalyticSpace} {x : X} {y : Y} {z : Z} {w : W}
variable {k n d m : ℕ} {P Q : ClosedIdeal X} {f : X ⟶ Y}
variable {E F L : Set X} {D : Set Y} {q : ℕ}

theorem onSet_mono (f : X ⟶ Y) (i : F ⊆ E) (q : ℕ) :
    onSet f F q ⊆ onSet f E q :=
  fun _ h => ⟨i h.1,h.2.trans (localDim_mono X.A
    (Eventually.of_forall fun _ t => ⟨i t.1,t.2⟩))⟩

theorem finite_at {G : Set (Set X)} (k : G.Finite) (x : X)
    (h : ∀ F ∈ G, localDim X.A F x ≤ q) :
    localDim X.A (⋃₀ G) x ≤ q := by
  induction G, k using Set.Finite.induction_on with
  | empty => exact finite_bound_union X.atlas Set.finite_empty (by simp) x
  | @insert F G _ _ ih =>
    rw [sUnion_insert,localDim_union]
    exact max_le (h F (mem_insert _ _)) (ih fun Z z => h Z (mem_insert_of_mem _ z))

theorem component_through (f : X ⟶ Y) (h : AnalyticSubset X.A E)
    (r : x ∈ onSet f E q) :
    ∃ F ∈ components X.A E, x ∈ onSet f F q := by
  obtain ⟨G,i,k,c,u⟩ := through X.atlas h x
  cases q with
  | zero =>
    obtain ⟨F,g,v⟩ := u.self_of_nhds r.1
    refine ⟨F,i g,v,?_⟩
    obtain ⟨n,e⟩ := localDim_finite X.atlas (show x ∈ F ∩ fibreSet f x from ⟨v,rfl⟩)
    rw [e,Nat.cast_le]
    exact Nat.zero_le _
  | succ q =>
    by_contra! b
    let P := fun F : Set X => F ∩ fibreSet f x
    have t : ∀ Z ∈ P '' G, localDim X.A Z x ≤ q := by
      rintro _ ⟨F,g,rfl⟩
      have ne : ¬ (q+1 : ℕ) ≤ localDim X.A (P F) x := fun l => b F (i g) ⟨c F g,l⟩
      obtain ⟨n,e⟩ := localDim_finite X.atlas (show x ∈ P F from ⟨c F g,rfl⟩)
      rw [e,Nat.cast_le] at ne
      exact e.le.trans (Nat.cast_le.mpr (by omega))
    have sub : ∀ᶠ z in 𝓝 x, z ∈ E ∩ fibreSet f x → z ∈ ⋃₀ (P '' G) := by
      filter_upwards [u] with z hz t
      obtain ⟨F,g,v⟩ := hz t.1
      exact ⟨P F,⟨F,g,rfl⟩,v,t.2⟩
    have a := r.2.trans ((localDim_mono X.A sub).trans (finite_at (k.image P) x t))
    exact Nat.not_succ_le_self q (Nat.cast_le.mp a)
end Oka.Grauert.AnalyticSpace.FibreDimension
