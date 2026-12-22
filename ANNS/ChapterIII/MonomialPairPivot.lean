module

public import ANNS.ChapterIII.MonomialPairTerms

/-! # ANNS III.2.71–72. Comparing the pivot with all generators -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1020000
set_option synthInstance.maxHeartbeats 246000

namespace ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Monomial

open Set
open scoped Classical
set_option maxRecDepth 5000
variable {ι σ : Type} {E : Faces ι} {u v : ι → ℕ} {i j : ι}
variable {F : Faces (Option ι)} {C : Finset ι} {k l : ι} {N : ℕ}

variable {w : σ → ι → ℕ} {c : ι → ℕ}

def Checked (A : Finset σ) (E : Faces ι) (w : σ → ι → ℕ) (c : ι → ℕ) : Prop :=
  ∀ a, a ∉ A → Ordered E c (w a)

def Checkable (A : Finset σ) : Prop :=
  ∀ {ι : Type} [Finite ι] {E : Faces ι} {w : σ → ι → ℕ} {c : ι → ℕ},
    Pivot E w c → Checked A E w c → Plan E w

theorem PairPlan.check {A : Finset σ} (p : σ) (low : Checkable A) (d : PairPlan E u v) :
    ∀ [Finite ι] {w : σ → ι → ℕ} {c : ι → ℕ},
      Pivot E w c → Checked (insert p A) E w c →
      u = c → v = w p → Plan E w := by
  induction d with
  | @finish ι E u v h =>
    intro _ w c hp hs eu ev
    apply low hp
    intro a ha
    rcases eq_or_ne a p with rfl|hne
    · rwa [← eu,← ev]
    exact hs _ (by simp [ha,hne])
  | @split ι E u v i j h _ ih =>
    intro _ w c hp hs eu ev
    subst u v
    have hk := hit_pair hp (Nat.zero_lt_of_lt h.2.1) j
    apply Plan.step {i,j} (two h.ne) hk
    intro F hf
    exact ih F hf (hp.raise hf hk) (fun a ha => (hs a ha).raise hf) rfl rfl

theorem checkable [Finite σ] (A : Finset σ) : Checkable A := by
  induction A using Finset.induction_on with
  | empty =>
    intro ι _ E w c hp hs
    have h : Compared E w c := fun a s hx => (hs a (Finset.notMem_empty _) s hx).symm
    exact h.plan hp
  | @insert p A _ ih =>
    intro ι _ E w c hp hs
    exact (pair_plan E _ _).check p ih hp hs rfl rfl

theorem Pivot.plan [Finite ι] [Finite σ] (hp : Pivot E w c) : Plan E w := by
  let _ := Fintype.ofFinite σ
  exact checkable Finset.univ hp fun a ha => (ha (Finset.mem_univ _)).elim

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Monomial
