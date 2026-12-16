module

public import Oka.Fredholm

/-! Runge approximation of the regular kernel on an invariant compact set. -/

@[expose] public section
noncomputable section
open Set Filter
open scoped Topology ContDiff Classical
namespace Oka.Cartan
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1100000
open Metric Complex MeasureTheory
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
variable (P : PathData V) {p : V} {m f g : V → ℂ} {k l : V × ℂ → ℂ}

namespace PathData



variable {I J : Type} [Fintype I] [Fintype J] {U : Set V}
variable {N : J → I → V → ℂ} {F : J → V → ℂ} {K : I → J → V × ℂ → ℂ}
variable {M : I → J → V → ℂ} {A B L : Set V}

omit [FiniteDimensional ℂ V] in
theorem tuple_bound (hl : IsCompact L) (hf : Hol L F) :
    ∃ C, 0 < C ∧ ∀ j, ∀ x ∈ L, ‖F j x‖ < C := by
  choose R hR using fun j => hl.exists_bound_of_continuousOn (hf j).continuousOn
  refine ⟨(∑ j, |R j|) + 1,by positivity,fun j x hx => ?_⟩
  exact lt_of_le_of_lt ((hR j x hx).trans ((le_abs_self _).trans
    (Finset.single_le_sum (f := fun j => |R j|) (fun _ _ => abs_nonneg _) (Finset.mem_univ j))))
    (lt_add_one _)

abbrev interval := Complex.ofReal '' P.J

theorem kernel_approx (hl : IsCompact L) (hc : Convex ℝ L) (hs : P.Stable L)
    (ha : IsCompact A) (hm : AnalyticOnNhd ℂ m L) {ε : ℝ} (hε : 0 < ε) :
    ∃ k : V × ℂ → ℂ, (∀ x ∈ A, ∀ t ∈ P.J, AnalyticAt ℂ k (x,(t:ℂ))) ∧
      ∀ x ∈ L, ∀ᶠ y in 𝓝 x, ∀ t ∈ P.J, AnalyticAt ℂ (P.kernel m - k) (y,(t:ℂ)) ∧
        ‖(P.kernel m - k) (y,t)‖ ≤ ε := by
  have hi : IsCompact P.interval := isCompact_Icc.image continuous_ofReal
  have hci : Convex ℝ P.interval := (convex_Icc _ _).linear_image ofRealCLM.toLinearMap
  have hg : AnalyticOnNhd ℂ (P.kernel m) (L ×ˢ P.interval) := by
    rintro ⟨x,t⟩ ⟨hx,u,hu,rfl⟩
    exact P.kernel_hol (hm x hx) (hm _ (hs x hx _ hu))
  obtain ⟨k,hk,he⟩ := runge (hl.prod hi) (hc.prod hci)
    ((ha.union hl).prod hi) hg hε
  refine ⟨k,fun x hx t ht => hk _ ⟨.inl hx,t,ht,rfl⟩,fun x hx => ?_⟩
  apply tube isCompact_Icc
  intro t ht
  have hy : (x,(t:ℂ)) ∈ L ×ˢ P.interval := ⟨hx,t,ht,rfl⟩
  have hd : AnalyticAt ℂ (P.kernel m - k) (x,(t:ℂ)) := (hg _ hy).sub (hk _ ⟨.inr hx,t,ht,rfl⟩)
  have he' := hd.continuousAt.norm.eventually_lt_const (he _ hy)
  have hcont : Tendsto (fun z : V × ℝ => (z.1,(z.2:ℂ))) (𝓝 (x,t)) (𝓝 (x,(t:ℂ))) :=
    (continuous_fst.prodMk (continuous_ofReal.comp continuous_snd)).continuousAt.tendsto
  exact hcont.eventually (hd.eventually_analyticAt.and (he'.mono (fun _ h => h.le)))

theorem absorb (h : Plate P A B L) (hl : IsCompact L) (hc : Convex ℝ L)
    (hs : P.Stable L) (ha : IsCompact A) (hi : A ∩ B ⊆ L)
    (hm : ∀ i j, AnalyticOnNhd ℂ (M i j) L) (hn : ∀ j i, AnalyticOnNhd ℂ (N j i) L)
    (hf : Hol L F) :
    ∃ (W : Set V) (k : I → J → V × ℂ → ℂ) (b : J → V → ℂ),
      IsOpen W ∧ A ∩ B ⊆ W ∧ Plate P A B W ∧ P.Stable W ∧
      (∀ i j, AnalyticOnNhd ℂ (M i j) W) ∧ Hol W b ∧
      (∀ i j, ∀ x ∈ A, ∀ t ∈ P.J, AnalyticAt ℂ (k i j) (x,(t:ℂ))) ∧
      ∀ j, ∀ x ∈ W, b j x + P.op N (fun i j => P.kernel (M i j) - k i j) b j x = F j x := by
  obtain ⟨H,hH,hb⟩ := tuple_bound hl (F := fun s : J ⊕ J × I =>
    Sum.elim F (fun t => N t.1 t.2) s) (by rintro (j|⟨j,i⟩); exact hf j; exact hn j i)
  let a : ℝ := Fintype.card I * (H * (Fintype.card J * |P.b-P.a|))
  have h0 : 0 ≤ a := by unfold a; positivity
  let ε : ℝ := 1/2 / (a+1)
  have hε : 0 < ε := by unfold ε; positivity
  have he : Fintype.card I * (H * (Fintype.card J * (ε * |P.b-P.a|))) ≤ 1/2 := by
    have ht : (a+1)*ε = 1/2 := mul_div_cancel₀ _ (by positivity : a+1 ≠ 0)
    calc
      _ = a * ε := by unfold a; ring
      _ ≤ (a+1)*ε := by gcongr; linarith
      _ = _ := ht
  choose k hk hk' using fun i j => P.kernel_approx hl hc hs ha (hm i j) hε
  let D := fun i j => P.kernel (M i j) - k i j
  let U := {x | (∀ j, AnalyticAt ℂ (F j) x ∧ ‖F j x‖ ≤ H) ∧
    (∀ j i, AnalyticAt ℂ (N j i) x ∧ ‖N j i x‖ ≤ H) ∧
    (∀ i j, AnalyticAt ℂ (M i j) x) ∧
    (∀ i j, ∀ t ∈ P.J, AnalyticAt ℂ (D i j) (x,(t:ℂ)) ∧ ‖D i j (x,t)‖ ≤ ε)}
  have hu : ∀ x ∈ L, U ∈ 𝓝 x := by
    intro x hx
    refine Eventually.and (eventually_all.mpr (fun j => ?_))
      (Eventually.and (eventually_all.mpr (fun j => eventually_all.mpr (fun i => ?_)))
        (Eventually.and (eventually_all.mpr (fun i => eventually_all.mpr
          (fun j => (hm i j x hx).eventually_analyticAt))) (eventually_all.mpr
            (fun i => eventually_all.mpr (fun j => hk' i j x hx)))))
    · exact (hf j x hx).eventually_analyticAt.and
        (((hf j x hx).continuousAt.norm.eventually_lt_const (hb (.inl j) x hx)).mono
          (fun _ hh => hh.le))
    · exact (hn j i x hx).eventually_analyticAt.and
        (((hn j i x hx).continuousAt.norm.eventually_lt_const (hb (.inr (j,i)) x hx)).mono
          (fun _ hh => hh.le))
  obtain ⟨W,ho,hw,hp,hst,hsu⟩ := stable_near h hi hu
  obtain ⟨b,ha',he'⟩ := P.solve (N := N) (F := F) (K := D) ho hst
    (fun j _ hx => ((hsu hx).1 j).1) hH.le hε.le (fun j _ hx => ((hsu hx).1 j).2)
    (fun j i _ hx => (hsu hx).2.1 j i) (fun i j _ hx => (hsu hx).2.2.2 i j) he
  exact ⟨W,k,b,ho,hw,hp,hst,fun i j _ hx => (hsu hx).2.2.1 i j,ha',hk,he'⟩

end PathData

end Oka.Cartan
