module

public import ANNS.ChapterIII.WeierstrassComplexify
public import ANNS.ChapterIII.WeierstrassNeighborhood
public import ANNS.ChapterIII.WeierstrassReflection
public import ANNS.ChapterIII.WeierstrassDirection

/-! # Real analytic germs and reflected Weierstrass families -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1200000

open scoped Classical

open Set Filter Topology ANNS.RootContinuity
namespace ANNS.ChapterIII.Triangulations.WeierstrassLift

variable {k n : ℕ} {I : Type}

abbrev Base (k : ℕ) := Fin k → ℝ
abbrev Space (k : ℕ) := Base k × ℝ

def castPair (x : Space k) : (Fin k → ℂ) × ℂ := (incl x.1,x.2)

theorem tendsto_cast (k : ℕ) : Tendsto (@castPair k) (𝓝 0) (𝓝 0) := by
  have hc : Continuous (@castPair k) :=
    ((inclL k).continuous.comp continuous_fst).prodMk
      (Complex.continuous_ofReal.comp continuous_snd)
  have hz : castPair (0 : Space k) = 0 := Prod.ext (incl_zero _) Complex.ofReal_zero
  exact hz ▸ hc.tendsto 0

variable {f : Space k → ℝ} {g : I → Space k → ℝ}

theorem vertical_order {F : (Fin k → ℂ) × ℂ → ℂ}
    (h : ¬ ∀ᶠ t in 𝓝 (0 : ℝ), f (0,t) = 0)
    (he : ∀ᶠ x in 𝓝 (0 : Space k), F (incl x.1, (x.2 : ℂ)) = (f x : ℂ)) :
    ∃ n : ℕ, analyticOrderAt (fun w : ℂ => F (0,w)) 0 = n := by
  suffices hn : ¬ ∀ᶠ z in 𝓝 (0 : ℂ), F (0,z) = 0 from
    ⟨_,(Nat.cast_analyticOrderNatAt (mt analyticOrderAt_eq_top.mp hn)).symm⟩
  intro hz
  have ht : Tendsto Complex.ofReal (𝓝 (0 : ℝ)) (𝓝 0) := by
    simpa only [Complex.ofReal_zero] using Complex.continuous_ofReal.tendsto (0 : ℝ)
  have ht' : Tendsto (fun t : ℝ => ((0 : Base k),t)) (𝓝 0) (𝓝 0) :=
    (continuous_const.prodMk continuous_id).tendsto 0
  apply h
  filter_upwards [ht.eventually hz,ht'.eventually he] with t h1 h2
  change F (incl (0 : Base k),(t : ℂ)) = (f (0,t) : ℂ) at h2
  rw [incl_zero] at h2
  exact Complex.ofReal_eq_zero.mp (h2.symm.trans h1)

/-- The first conclusion concerns all complex roots above a real point,
the second concerns real arguments. -/
theorem real_equations [Finite I] (hf : AnalyticAt ℝ f 0)
    (hn : ¬ ∀ᶠ t in 𝓝 (0 : ℝ), f (0,t) = 0) (hg : ∀ i, AnalyticAt ℝ (g i) 0) :
    ∃ (n : ℕ) (a : Base k → Fin n → ℂ) (b : I → Fin n → Base k → ℂ),
      (∀ j, AnalyticAt ℝ (fun y => a y j) 0) ∧ a 0 = 0 ∧
      (∀ i j, AnalyticAt ℝ (b i j) 0) ∧
      (∀ᶠ x in 𝓝 (0 : Base k × ℂ), x ∈ locus a → (x.1,star x.2) ∈ locus a) ∧
      ∀ᶠ x in 𝓝 (0 : Space k), (f x = 0 ↔ (x.1,(x.2 : ℂ)) ∈ locus a) ∧
        (f x = 0 → ∀ i, g i x = 0 ↔ cutValue b i x.1 (x.2 : ℂ) = 0) := by
  obtain ⟨F,hF,he⟩ := complexify hf
  choose G hG he' using fun i => complexify (hg i)
  obtain ⟨n,ho⟩ := vertical_order hn he
  obtain ⟨a,b,ha,h0,hb,h⟩ := local_equations hF ho hG
  let A := a ∘ inclL k
  let B := fun i j => b i j ∘ inclL k
  have hz := map_zero (inclL k)
  have hc (r : (Fin k → ℂ) → ℂ) (hr : AnalyticAt ℂ r 0) :
      AnalyticAt ℝ (r ∘ inclL k) 0 := by
    have hs : AnalyticAt ℝ r 0 := hr.restrictScalars
    exact hs.comp_of_eq ((inclL k).analyticAt 0) hz
  refine ⟨n,A,B,fun j => hc _ (ha j),by simp [A,h0],fun i j => hc _ (hb i j),?_,?_⟩
  · have hr : ∀ᶠ p in 𝓝 (0 : Space k),
        star (F (incl p.1,(p.2 : ℂ))) = F (incl p.1,(p.2 : ℂ)) := by
      filter_upwards [he] with p hp
      rw [hp,Complex.star_def,Complex.conj_ofReal]
    have hr' := reflect_zero (e := incl) (inclL k).continuous.continuousAt (incl_zero k) hF hr
    let r (x : Base k × ℂ) := (inclL k x.1,x.2)
    let s (x : Base k × ℂ) := (inclL k x.1,star x.2)
    have ht : Tendsto r (𝓝 0) (𝓝 0) := by
      have ht' : Continuous r := ((inclL k).continuous.comp continuous_fst).prodMk continuous_snd
      have hr0 : r 0 = 0 := Prod.ext hz rfl
      exact hr0 ▸ ht'.tendsto 0
    have hs : Tendsto s (𝓝 0) (𝓝 0) := by
      have hs' : Continuous s :=
        ((inclL k).continuous.comp continuous_fst).prodMk continuous_snd.star
      have hs0 : s 0 = 0 := Prod.ext hz (star_zero ℂ)
      exact hs0 ▸ hs'.tendsto 0
    filter_upwards [hr',ht.eventually h,hs.eventually h] with x hx hx₁ hx₂
    exact fun hx' => hx₂.1.mp (hx (hx₁.1.mpr hx'))
  filter_upwards [he,eventually_all.mpr he',(tendsto_cast k).eventually h] with x hx hy hz'
  have eq : f x = 0 ↔ F (castPair x) = 0 := by
    rw [castPair,hx,Complex.ofReal_eq_zero]
  refine ⟨eq.trans hz'.1,fun hfx i => ?_⟩
  have eq' : g i x = 0 ↔ G i (castPair x) = 0 := by
    rw [castPair,hy,Complex.ofReal_eq_zero]
  exact eq'.trans (hz'.2 (eq.mp hfx) i)

end ANNS.ChapterIII.Triangulations.WeierstrassLift
