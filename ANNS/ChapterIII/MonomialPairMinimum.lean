module

public import ANNS.ChapterIII.MonomialPairStrategy

/-! # ANNS III.2.71–72. A minimum from comparisons with the pivot and on its support -/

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

def active (c u : ι → ℕ) (i : ι) : ℕ := if 0 < c i then u i else 0

def Compared (E : Faces ι) (w : σ → ι → ℕ) (c : ι → ℕ) : Prop :=
  ∀ a, Ordered E (w a) c

theorem Compared.raise (h : Compared E w c) (t : Refines E C F) :
    Compared F (update C w) (Monomial.raise C c) :=
  fun a => (h a).raise t

theorem LeOn.of_active {s : Set ι} (h : LeOn (active c u) (active c v) s)
    (hu : LeOn u c s) : LeOn u v s := by
  intro i hi
  by_cases hc : 0 < c i
  · simpa [active,hc] using h i hi
  exact (hu i hi).trans (le_trans (Nat.le_of_not_gt hc) (Nat.zero_le _))

theorem Pivot.choose_min (h : Pivot E w c) (hc : Compared E w c)
    (ht : ∀ a b, Ordered E (active c (w a)) (active c (w b))) {s : Set ι} (hs : s ∈ E)
    (A : Finset σ) : ∃ a, LeOn (w a) c s ∧ ∀ b ∈ A, LeOn (w a) (w b) s := by
  induction A using Finset.induction_on with
  | empty =>
    obtain ⟨a,ha⟩ := h.divides s hs
    exact ⟨a,ha,fun b hb => (Finset.notMem_empty b hb).elim⟩
  | @insert b A _ ih =>
    obtain ⟨a,ha,he⟩ := ih
    by_cases ht' : LeOn (w a) (w b) s
    · exact ⟨a,ha,fun x hx => (Finset.mem_insert.mp hx).elim
        (fun eq => eq.symm ▸ ht') (he x)⟩
    have hb := (hc b s hs).resolve_right fun e => ht' (ha.trans e)
    have hg := (ht a b s hs).resolve_left fun e => ht' (e.of_active ha)
    refine ⟨b,hb,fun x hx => ?_⟩
    rcases Finset.mem_insert.mp hx with rfl|hx
    · exact LeOn.refl _ _
    exact (hg.of_active hb).trans (he _ hx)

theorem Pivot.principal [Finite σ] (h : Pivot E w c) (hc : Compared E w c)
    (ht : ∀ a b, Ordered E (active c (w a)) (active c (w b))) :
    Principal E w := by
  let _ := Fintype.ofFinite σ
  intro s hs
  obtain ⟨a,_,ha⟩ := h.choose_min hc ht hs Finset.univ
  exact ⟨a,fun b => ha b (Finset.mem_univ _)⟩

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Monomial
