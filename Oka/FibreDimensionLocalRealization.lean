module

public import Oka.FibreDimensionLocalJump

/-! Pointwise dimension inequalities at a source point lying over a specified target point. -/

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

theorem local_jump_realized (a : AnalyticSubset X.A E)
    (h : IsProperMap (fun x : E => f.base x.val)) (hy : y ∈ jumpOn f E q) :
    ∃ x ∈ onSet f E q, f.base x = y ∧
      localDim Y.A (jumpOn f E q) y + q ≤ localDim X.A E x := by
  obtain ⟨n,e⟩ := localDim_finite Y.atlas hy
  rw [e]
  cases n with
  | zero =>
    obtain ⟨x,w,k⟩ := hy
    rw [Nat.cast_zero,zero_add]
    exact ⟨x,w,k,w.2.trans <| localDim_mono X.A (Eventually.of_forall fun _ h => h.1)⟩
  | succ n =>
    by_contra! v
    have i : ∀ x ∈ onSet f E q, f.base x = y →
        localDim X.A E x ≤ ((n+q : ℕ) : WithBot ℕ∞) := by
      intro x hx w
      have l := v x hx w
      obtain ⟨d,t⟩ := localDim_finite X.atlas hx.1
      rw [t,← Nat.cast_add,Nat.cast_lt] at l
      rw [t,Nat.cast_le]
      omega
    have p := local_jump_bound_at a h i
    rw [e,Nat.cast_le] at p
    exact (Nat.lt_succ_self n).not_ge p

theorem local_image_realized (a : AnalyticSubset X.A E)
    (h : IsProperMap (fun x : E => f.base x.val)) (hy : y ∈ f.base '' E) :
    ∃ x ∈ E, f.base x = y ∧ localDim Y.A (f.base '' E) y ≤ localDim X.A E x := by
  rw [← jumpOn_zero] at hy ⊢
  obtain ⟨x,hx,g,v⟩ := local_jump_realized a h hy
  rw [Nat.cast_zero,add_zero] at v
  exact ⟨x,hx.1,g,v⟩

theorem local_support_realized {M : SheafOfModules.{0} X.R}
    (h : ProperSupport f.base M) (m : Coherent X.R M)
    (hy : y ∈ moduleSupport ((image f q).obj M)) :
    ∃ x ∈ onSet f (moduleSupport M) q, f.base x = y ∧
      localDim Y.A (moduleSupport ((image f q).obj M)) y + q ≤
        localDim X.A (moduleSupport M) x := by
  have p := support_bound h m q
  obtain ⟨x,hx,l,w⟩ := local_jump_realized
    (support_analytic_thickening X.T X.atlas m) h (p hy)
  exact ⟨x,hx,l,(add_le_add_left
    (localDim_mono Y.A (Eventually.of_forall fun _ u => p u)) _).trans w⟩
end Oka.Grauert.AnalyticSpace.FibreDimension
