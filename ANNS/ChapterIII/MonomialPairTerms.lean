module

public import ANNS.ChapterIII.MonomialPairActive

/-! # ANNS III.2.71–72. Simultaneous ordering of finitely many terms on the pivot support -/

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

def Sortable (A : Finset (σ × σ)) : Prop :=
  ∀ {ι : Type} [Finite ι] {E : Faces ι} {w : σ → ι → ℕ} {c : ι → ℕ},
    Pivot E w c → Compared E w c → Sorted A E w c → Plan E w

theorem PairPlan.sort {A : Finset (σ × σ)} (p : σ × σ)
    (low : Sortable A) (d : PairPlan E u v) :
    ∀ [Finite ι] {w : σ → ι → ℕ} {c : ι → ℕ},
      Pivot E w c → Compared E w c → Sorted (insert p A) E w c →
      u = active c (w p.1) → v = active c (w p.2) → Plan E w := by
  induction d with
  | @finish ι E u v h =>
    intro _ w c hp hc hs eu ev
    apply low hp hc
    intro a ha
    rcases eq_or_ne a p with rfl|hne
    · rwa [← eu,← ev]
    exact hs _ (by simp [ha,hne])
  | @split ι E u v i j h _ ih =>
    intro _ w c hp hc hs eu ev
    subst u v
    have ht := h.active_pos
    have hk := hit_pair hp ht.1 j
    apply Plan.step {i,j} (two h.ne) hk
    intro F hf
    exact ih F hf (hp.raise hf hk) (hc.raise hf) (hs.raise ht h.ne hf)
      (active_raise ht h.ne _).symm (active_raise ht h.ne _).symm

theorem sortable [Finite σ] (A : Finset (σ × σ)) : Sortable A := by
  induction A using Finset.induction_on with
  | empty =>
    intro ι _ E w c hp hc hs
    exact .finish (hp.principal hc fun a b => hs (a,b) (Finset.notMem_empty _))
  | @insert p A _ ih =>
    intro ι _ E w c hp hc hs
    exact (pair_plan E _ _).sort p ih hp hc hs rfl rfl

theorem Compared.plan [Finite ι] [Finite σ] (h : Compared E w c) (hp : Pivot E w c) :
    Plan E w := by
  let _ := Fintype.ofFinite σ
  exact sortable Finset.univ hp h fun a ha => (ha (Finset.mem_univ _)).elim

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Monomial
