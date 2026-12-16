module

public import Oka.GoodPart
public import Oka.SecondInduction

/-! A denominator criterion for weak relations and the third coherence theorem for monic covers. -/

@[expose] public section
noncomputable section
open Set Filter Polynomial
open scoped Topology ContDiff Classical
namespace Oka.Third
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1100000
open Second FiniteMap
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
open Weak
variable {n : ℕ} {p : V} {q : V × ℂ} {c : Fin (n+1) → V → ℂ} {d : V → ℂ}
variable {f : V × ℂ → ℂ}

theorem denominator_relations {Z S : Set V} {b : V → ℂ} (hZ : AnalyticSetAt Z p)
    (hd : AnalyticAt ℂ d p) (hs : ∀ᶠ z in 𝓝 p, z ∈ S ↔ z ∈ Z ∧ d z ≠ 0)
    (hb : ∀ᶠ z in 𝓝 p, z ∈ S → b z ≠ 0)
    (h : ∀ f, WeakGerm S p f → ∃ u : V → ℂ, AnalyticAt ℂ u p ∧
      ∀ᶠ z in 𝓝 p, z ∈ S → u z = b z * f z) :
    Relations S p := by
  intro I _ F hF
  choose u hu he using fun i => h _ (hF i)
  apply restrict_congr (Restricts.equation (okaII V Z p hZ) (fun i => d * u i)
    (fun i => hd.mul (hu i)))
  filter_upwards [hs,hb,Filter.eventually_all.mpr he] with z hz hzb hze v
  by_cases hg : z ∈ S
  · have h' (i) := hze i hg
    simp only [LinearTest,Pi.mul_apply,h',mul_assoc,← Finset.mul_sum,mul_eq_zero,
      or_iff_right (hzb hg),or_iff_right (hz.mp hg).2, (hz.mp hg).1,hg,true_implies]
  · simp only [hg,false_implies,iff_true]
    intro hZ'
    have hd' : d z = 0 := Classical.byContradiction fun hn => hg (hz.mpr ⟨hZ',hn⟩)
    simp [hd']

theorem SimpleCover.coherent (h : SimpleCover c d q.1) : CoherentAt (good c d) q := by
  have hπ : Tendsto Prod.fst (𝓝 q) (𝓝 q.1) := continuous_fst.continuousAt
  refine ⟨h.uniform (q := q),denominator_relations (Z := hypersurface c) (S := good c d) (p := q) (b := fun z => branch c z.1)
    (model_analytic_set (q := q) h.coeff) (d := fun z => d z.1)
    (h.analytic.comp_of_eq analyticAt_fst rfl) (Eventually.of_forall fun _ => Iff.rfl) ?_
    (fun _ hf => h.denominator (q := q) hf)⟩
  filter_upwards [hπ.eventually h.sep] with z hz hg using hz hg.2

theorem monic_coherent (hn : 0 < n) (ht : ∀ x, c (Fin.last n) x = 1)
    (hc : ∀ i, AnalyticAt ℂ (c i) q.1) (hs : ∃ᶠ x in 𝓝 q.1, (family c x).Separable) :
    CoherentAt (smooth (hypersurface c)) q := by
  have h : SimpleCover c (branch c) q.1 :=
    ⟨hn,ht,hc,branch_analytic hc,hs.mono (fun x h' => (branch_ne ht x).mpr h'),
      Eventually.of_forall fun _ => id⟩
  exact (h.dense (q := q)).transfer (h.coherent (q := q))

end Oka.Third
