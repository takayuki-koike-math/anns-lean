module

public import ANNS.ChapterIII.PrimePeak

/-! # ANNS III.2.90. The maximum principle on an arbitrary analytic germ by Noetherian induction, without purity, normalization or resolution. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1350000
set_option synthInstance.maxHeartbeats 210000
namespace ANNS.ChapterIII.Plurisubharmonic.Maximum

open ANNS.OneVariable Real Metric MeasureTheory Filter Set
open scoped Topology ContDiff Classical

open ComplexTangent ComplexGeometry

variable {n m : ℕ} {U : Set (H n)} {f : H n → WithBot ℝ} {G : H n → ℝ}
    {D : Set ℂ} {z : ℂ} {ε r : ℝ} {γ : ℂ → H n}

open Parametrization Oka.FiniteMap

variable {Z : Set (H n)} {π₀ : H n → H m} {W : Set (H m)}
    {d : H m → ℂ} {b : ℂ → H m} {q : ℕ}

open Oka Oka.Second Oka.Third

theorem analytic_germ {x : H n} (hZ : AnalyticSetAt Z x)
    (hu : IsOpen U) (hx : x ∈ U) (hp : Psh U f)
    (hm : ∀ᶠ y in 𝓝 x,y ∈ Z → f y ≤ f x) :
    ∀ᶠ y in 𝓝 x,y ∈ Z → f y = f x := by
  have hw : WellFounded ((· > ·) : Ideal (HolGerm (H n)) → Ideal (HolGerm (H n)) → Prop) :=
    IsNoetherian.wf (HolGerm.noetherian _)
  generalize hI : ideal Z x = I
  induction I using hw.induction generalizing Z with
  | h I ih =>
    subst I
    by_cases hz : x ∈ Z
    · by_cases hr : (ideal Z x).IsPrime
      · exact prime_at hZ hz hr hu hx hp hm
      obtain ⟨A,B,hA,hB,ha,hb,he⟩ := split_nonprime hZ hz hr
      have ha' : ∀ᶠ y in 𝓝 x,y ∈ A → f y ≤ f x :=
        (he.and hm).mono fun _ hy h ↦ hy.2 (hy.1.mpr (Or.inl h))
      have hb' : ∀ᶠ y in 𝓝 x,y ∈ B → f y ≤ f x :=
        (he.and hm).mono fun _ hy h ↦ hy.2 (hy.1.mpr (Or.inr h))
      filter_upwards [he,ih _ ha hA ha' rfl,ih _ hb hB hb' rfl] with y hy hyA hyB h
      exact (hy.mp h).elim hyA hyB
    exact (analytic_away hZ hz).mono fun _ hy h ↦ (hy h).elim

theorem maximum_on {x : H n} (hZ : AnalyticSetAt Z x)
    (hu : IsOpen U) (hx : x ∈ U) (hp : Psh U f) (hm : IsLocalMaxOn f Z x) :
    ∀ᶠ y in 𝓝[Z] x,f y = f x := by
  apply eventually_nhdsWithin_iff.mpr
  exact analytic_germ hZ hu hx hp (eventually_nhdsWithin_iff.mp hm)

end ANNS.ChapterIII.Plurisubharmonic.Maximum
