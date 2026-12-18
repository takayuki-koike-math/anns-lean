module

public import Oka.FractionAlgebra
public import Oka.WeakLocal

/-! Fractions integral over a reduced analytic local ring are locally bounded and give weak functions. -/

@[expose] public section
noncomputable section
open Set Filter Polynomial
open scoped Topology ContDiff Classical
namespace Oka.Third
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1100000
open Second FiniteMap
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
variable {S T Z : Set V} {p : V} {f g : V → ℂ}
variable {d : V → ℂ}

theorem weak_quotient (hZ : AnalyticSetAt Z p) (hf : AnalyticAt ℂ f p)
    (hd : AnalyticAt ℂ d p) (hn : residue Z p (germAt d p hd) ∈ nonZeroDivisors (LocalRing Z p))
    {M : ℝ} (hb : ∀ᶠ z in 𝓝 p, z ∈ smooth Z → d z ≠ 0 → ‖f z / d z‖ ≤ M) :
    ∃ g : V → ℂ, WeakGerm (smooth Z) p g ∧
      ∀ᶠ z in 𝓝 p, z ∈ smooth Z → g z * d z = f z := by
  obtain ⟨S,h,_⟩ := dense_patch hZ
  have h' := h.restrict hZ hd (dense_of_nz hZ hd hn)
  have hw : WeakGerm {z | z ∈ S ∧ d z ≠ 0} p (f / d) := by
    refine ⟨max 0 M,le_max_left _ _,?_⟩
    filter_upwards [hf.eventually_analyticAt,hd.eventually_analyticAt,hb,h'.sub]
      with z ha ha' h' hz hs
    exact ⟨⟨f/d,ha.div ha' hs.2,Eventually.of_forall fun _ _ => rfl⟩,
      le_max_of_le_right (h' (hz hs) hs.2)⟩
  obtain ⟨g,hg,hge⟩ := h'.extend hw
  have hg' := hg.mul (weak_of_analytic _ hd)
  refine ⟨g,hg,?_⟩
  filter_upwards [hg'.near,h'.dense,h'.sub.eventually_nhds,hge.eventually_nhds,
    hf.eventually_analyticAt] with z ha hz hs he hzf hzs
  apply dense_agree (S := {z | z ∈ S ∧ d z ≠ 0}) (f := g*d) (g := f) (hz hzs.1) hs hzs (ha.reg hzs) ⟨f,hzf,Eventually.of_forall fun _ _ => rfl⟩
  filter_upwards [he] with w hw hw'
  rw [Pi.mul_apply,hw hw',Pi.div_apply,div_mul_cancel₀ _ hw'.2]

omit [FiniteDimensional ℂ V] in
theorem lift_monic {P : (LocalRing Z p)[X]} (hm : P.Monic) :
    ∃ (c : Fin (P.natDegree+1) → V → ℂ) (hc : ∀ i, AnalyticAt ℂ (c i) p),
      (∀ i, residue Z p (germAt (c i) p (hc i)) = P.coeff i.val) ∧
      ∀ x, c (Fin.last P.natDegree) x = 1 := by
  have h (i : Fin (P.natDegree+1)) :
      ∃ (b : V → ℂ) (hb : AnalyticAt ℂ b p), residue Z p (germAt b p hb) = P.coeff i.val ∧
        (i = Fin.last P.natDegree → ∀ x, b x = 1) := by
    by_cases hi : i = Fin.last P.natDegree
    · subst i
      exact ⟨fun _ => 1,analyticAt_const,by rw [Fin.val_last,hm.coeff_natDegree]; rfl,by simp⟩
    obtain ⟨b,hb,he⟩ := residue_surj (P.coeff i.val)
    exact ⟨b,hb,he,fun h' => (hi h').elim⟩
  choose c hc he ht using h
  exact ⟨c,hc,he,ht _ rfl⟩

abbrev Meromorphic (Z : Set V) (p : V) := FractionRing (LocalRing Z p)

omit [FiniteDimensional ℂ V] in
theorem integral_bound {x : Meromorphic Z p} (hx : IsIntegral (LocalRing Z p) x)
    (hf : AnalyticAt ℂ f p) (hd : AnalyticAt ℂ d p)
    (he : x * algebraMap _ (Meromorphic Z p) (residue Z p (germAt d p hd)) =
      algebraMap _ (Meromorphic Z p) (residue Z p (germAt f p hf))) :
    ∃ M : ℝ, ∀ᶠ z in 𝓝 p, z ∈ Z → d z ≠ 0 → ‖f z / d z‖ ≤ M := by
  obtain ⟨P,hm,hP⟩ := clear_integral hx he
  obtain ⟨c,hc,hce,ht⟩ := lift_monic hm
  let s := fun (i : Fin (P.natDegree+1)) (z : V) =>
    c i z * f z ^ i.val * d z ^ (P.natDegree-i.val)
  have hs (i) : AnalyticAt ℂ (s i) p := ((hc i).mul (hf.pow _)).mul (hd.pow _)
  have ha := analytic_sum Finset.univ s (fun i _ => hs i)
  have hz : ∀ᶠ z in 𝓝 p, z ∈ Z → ∑ i, s i z = 0 := by
    apply (residue_zero ha).mp
    rw [germAt_sum _ _ hs ha,map_sum,← hP]
    apply Finset.sum_congr rfl
    intro i _
    rw [← hce,← map_pow,← map_pow,← map_mul,← map_mul]
    rfl
  refine ⟨max 1 (∑ i : Fin P.natDegree, (‖c i.castSucc p‖ + 1)),?_⟩
  filter_upwards [hz,Filter.eventually_all.mpr fun i => (hc i).continuousAt.norm.eventually_lt_const
    (lt_add_one _)] with z h' hK hs' hn
  exact (root_bound ht z _ (root_of_clear hn (h' hs'))).trans
    (max_le_max le_rfl (Finset.sum_le_sum fun i _ => (hK _).le))

theorem integral_weak (hZ : AnalyticSetAt Z p) (x : Meromorphic Z p)
    (hx : IsIntegral (LocalRing Z p) x) (a b : LocalRing Z p)
    (hn : b ∈ nonZeroDivisors (LocalRing Z p))
    (he : x * algebraMap _ (Meromorphic Z p) b = algebraMap _ (Meromorphic Z p) a) :
    ∃ u : WeakLocal Z p, u * algebraMap _ (WeakLocal Z p) b = algebraMap _ (WeakLocal Z p) a := by
  obtain ⟨f,hf,rfl⟩ := residue_surj a
  obtain ⟨d,hd,rfl⟩ := residue_surj b
  obtain ⟨_,hb⟩ := integral_bound hx hf hd he
  obtain ⟨g,hg,hge⟩ := weak_quotient hZ hf hd hn (hb.mono fun _ hz hs => hz hs.1)
  exact ⟨_,(weak_scalar_product hg hd hf).mpr hge⟩

end Oka.Third
