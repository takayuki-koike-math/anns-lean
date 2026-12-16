module

public import Oka.SteinB

/-! Pass the difference equation to a sheaf with a locally terminating filtration.
The successive corrections stabilize separately on every member of the exhaustion. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Stein
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2300000
open AnalyticSheaf Transfer Cartan
variable {X : Type} [TopologicalSpace X]
variable {U W T : Opens X} {I J L : Type} {p : X}
variable {A : Functions X}
namespace Tower
variable (E : Tower A) {F G : AbSheaf X}


abbrev Rows (F : AbSheaf X) := ∀ n, ASec F (E.L n)

def Telescopes (F : AbSheaf X) :=
  ∀ d : E.Rows F, ∃ b : E.Rows F, ∀ n, b n = d n + E.down F (b (n+1))

theorem coherent_telescopes [T2Space X] (H : IsStein A)
    {M : SheafOfModules.{0} A.R} (hm : Coherent A.R M) :
    E.Telescopes (forgetMod M) := by
  obtain ⟨B⟩ := frames E H hm
  obtain ⟨ε,ha,ht⟩ := B.solution H hm Set.subsingleton_empty
  have hs : E.Sum (B.Small ∅ ε) := by
    intro d hd
    obtain ⟨c,_,hc⟩ := ht d hd
    exact ⟨fun n => B.combine n (c n),hc⟩
  intro d
  obtain ⟨c,hc⟩ := E.differences ha hs (fun n => d (n+1))
  exact ⟨fun n => d n + c n,fun n => by rw [map_add,← hc]⟩

theorem adjust (S : ShortComplex (AbSheaf X)) (hS : S.ShortExact)
    (h : E.Telescopes S.X₃) (hl : ∀ n, Function.Surjective (aa S.g (E.L n)))
    (d : E.Rows S.X₂) :
    ∃ (b : E.Rows S.X₂) (e : E.Rows S.X₁), ∀ n,
      b n = d n + E.down S.X₂ (b (n+1)) - aa S.f _ (e n) := by
  obtain ⟨u,hu⟩ := h (fun n => aa S.g _ (d n))
  choose b hb using fun n => hl n (u n)
  have he (n) : ∃ t, aa S.f (E.L n) t = d n + E.down S.X₂ (b (n+1)) - b n := by
    refine TopCat.Sheaf.sections_exact_of_left_exact hS.exact hS.mono_f _ ?_
    change aa S.g _ (d n + E.down S.X₂ (b (n+1)) - b n) = 0
    dsimp only [down]
    rw [map_sub,map_add,← rr_aa,hb,hb,sub_eq_zero]
    exact (hu n).symm
  choose e he' using he
  exact ⟨b,e,fun n => by rw [he',sub_sub_cancel]⟩

theorem telescope_sum (d : E.Rows F) (v b : ℕ → E.Rows F)
    (h0 : ∀ n, v 0 n = d n)
    (h : ∀ k n, b k n = v k n + E.down F (b k (n+1)) - v (k+1) n)
    (ht : ∀ n, ∃ N, ∀ k ≥ N, b k n = 0 ∧ v k n = 0) :
    ∃ c : E.Rows F, ∀ n, c n = d n + E.down F (c (n+1)) := by
  choose N hN using ht
  let c : E.Rows F := fun n => ∑ k ∈ Finset.range (N n), b k n
  have hc (n m : ℕ) (hm : N n ≤ m) : c n = ∑ k ∈ Finset.range m, b k n :=
    Finset.sum_subset (Finset.range_mono hm) (fun k _ hk =>
      (hN n k (le_of_not_gt (fun hl => hk (Finset.mem_range.mpr hl)))).1)
  refine ⟨c,fun n => ?_⟩
  let m := max (N n) (N (n+1))
  rw [hc n m (le_max_left _ _),hc (n+1) m (le_max_right _ _)]
  have e (l : ℕ) : (∑ k ∈ Finset.range l, b k n) =
      d n + E.down F (∑ k ∈ Finset.range l, b k (n+1)) - v l n := by
    induction l with
    | zero => simp [h0]
    | succ l ih =>
      rw [Finset.sum_range_succ,Finset.sum_range_succ,map_add,ih,h l n]
      abel
  rw [e,(hN n m (le_max_left _ _)).2,sub_zero]

end Tower

end Oka.Stein
