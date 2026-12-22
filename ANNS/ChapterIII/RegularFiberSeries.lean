module

public import ANNS.ChapterIII.SumIntegral
public import ANNS.ChapterIII.RegularIntegralTheorem

/-! # ANNS III.2.99. Countably many charts with absolute integrability along fibers. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2270000
set_option synthInstance.maxHeartbeats 220000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
namespace ANNS.ChapterIII.RegularIntegration

set_option backward.defeqAttrib.useBackward true
open Set Function Filter MeasureTheory Slicing
open scoped Topology
variable {X Y ι : Type} [MeasurableSpace Y] {μ : Measure Y}

theorem series_integrable [Countable ι] {G : ι → Y → ℂ}
    (hi : ∀ i, Integrable (G i) μ) (hn : Summable fun i => ∫ z, ‖G i z‖ ∂μ) :
    Integrable (fun z => ∑' i, G i z) μ ∧ ∀ᵐ z ∂μ, Summable (fun i => G i z) := by
  rcases finite_or_infinite ι with h | h
  · let := Fintype.ofFinite ι
    refine ⟨?_,ae_of_all _ fun _ => hasSum_fintype _ |>.summable⟩
    simp_rw [tsum_fintype]
    exact integrable_finsetSum Finset.univ fun i _ => hi i
  obtain ⟨e⟩ := nonempty_equiv_of_countable (α := ℕ) (β := ι)
  obtain ⟨ha,hb⟩ := summability (G := G ∘ e) (fun _ => hi _) (e.summable_iff.mpr hn)
  have he : (fun z => ∑' i, (G ∘ e) i z) = fun z => ∑' i, G i z :=
    funext fun z => e.tsum_eq (fun i => G i z)
  rw [he] at ha
  exact ⟨ha,hb.mono fun _ hz => e.summable_iff.mp hz⟩

theorem fiber_norm {G : X → ℂ} {a b : ℂ}
    (ha : HasSum G a) (hb : HasSum (fun x => (‖G x‖ : ℂ)) b) :
    ‖a‖ ≤ b.re ∧ ‖b‖ = b.re ∧ Summable (fun x => ‖G x‖) := by
  have he : HasSum (fun x => ‖G x‖) b.re := Complex.hasSum_re hb
  have hc : b = ↑b.re := hb.unique (Complex.hasSum_ofReal.mpr he)
  refine ⟨ha.norm_le_of_bounded he (fun _ => le_rfl),?_,he.summable⟩
  have hn : 0 ≤ b.re := he.nonneg fun _ => norm_nonneg _
  exact (congrArg norm hc).trans ((Complex.norm_real _).trans (Real.norm_of_nonneg hn))

theorem fiber_interchange {G : ι → X → ℂ} {g h : ι → ℂ}
    (ha : ∀ i, HasSum (G i) (g i))
    (hb : ∀ i, HasSum (fun x => (‖G i x‖ : ℂ)) (h i)) (hs : Summable h) :
    HasSum (fun x => ∑' i, G i x) (∑' i, g i) := by
  have ht : Summable (uncurry G) := by
    apply summable_norm_iff.mp
    apply (summable_prod_of_nonneg (fun _ => norm_nonneg _)).mpr
    refine ⟨fun i => (fiber_norm (ha i) (hb i)).2.2,?_⟩
    apply hs.norm.congr
    intro i
    exact (fiber_norm (ha i) (hb i)).2.1.trans (Complex.hasSum_re (hb i)).tsum_eq.symm
  apply ht.prod_symm.prod.hasSum_iff.mpr
  exact ht.tsum_comm.trans (tsum_congr fun i => (ha i).tsum_eq)

end ANNS.ChapterIII.RegularIntegration

