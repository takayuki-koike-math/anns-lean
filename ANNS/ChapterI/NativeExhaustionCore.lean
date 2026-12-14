module

public import ANNS.ChapterI.SublevelInduction
public import ANNS.ChapterI.NativeSupportDetection
public import ANNS.ChapterI.NativeRelativeGerms
public import ANNS.ChapterI.NativeFiniteEnd

/-! # I.8.49(ii). A regular high sublevel detects every ordinary cohomology class

Closedness at a limiting height follows from compactly supported tests.
Openness to the right is a relative vanishing theorem near the compact
closed sublevel. The result uses no global trivialization at infinity. -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 200000
open CategoryTheory Set Function Topology Bundle MeasureTheory TopologicalSpace
open scoped ContDiff Manifold

namespace ANNS.NativeFixedIntegration
open BundleConnection Primal

variable {ι M G : Type*} {n : ℕ} [TopologicalSpace M] [ChartedSpace (Fin n → ℝ) M]
    [IsManifold 𝓘(ℝ,Fin n → ℝ) ∞ M] [T2Space M] [SigmaCompactSpace M]
    [Group G] [TopologicalSpace G]
    {r : ℕ} [DistribMulAction G (Fin r → ℂ)] [SMulCommClass G ℂ (Fin r → ℂ)]
    [ContinuousSMul G (Fin r → ℂ)] (c : CousinData.Cocycle ι M G) (hc : c.IsFlat)
    (A : SmoothBundle.AdaptedCenters (E := Fin n → ℝ)
      (Fin r → ℂ) (c.NativeFiber (F := Fin r → ℂ) hc))
    (O : OrientedAtlasIntegral.OrientedCover A.chart) (K : CompactExhaustion M)

open NativeOpenFlat RegularHalfBall

variable (f : M → ℝ) (hf : ContMDiff 𝓘(ℝ,Fin n → ℝ) 𝓘(ℝ,ℝ) ∞ f)
    (hsub : ∀ s : ℝ, IsCompact (f ⁻¹' Iic s))

include hsub in
theorem regular_sublevel_extension (s : ℝ)
    (hs : ∀ y, f y=s → Surjective (mfderiv 𝓘(ℝ,Fin n → ℝ) 𝓘(ℝ,ℝ) f y))
    (p : ℕ) (x : NativeOpenFlat.Cohomology c hc A ⊤ p)
    (hx : cohomologyRestriction c hc A (lower f hf.continuous s) ⊤ le_top p x=0) :
    ∃ b > s, ∀ t ≤ b, cohomologyRestriction c hc A (lower f hf.continuous t) ⊤ le_top p x=0 := by
  let B := lower f hf.continuous s
  have hl : ∀ y ∈ f ⁻¹' Iic s, ∀ V : Opens M, y ∈ V →
      ∃ U : Opens M, y ∈ U ∧ U ≤ V ∧ RestrictionIso c hc A B U := by
    intro y hy V hv
    rcases lt_or_eq_of_le (show f y ≤ s from hy) with ht|ht
    · exact ⟨V ⊓ B,⟨hv,ht⟩,inf_le_left,restrictionIso_of_le c hc A B _ inf_le_right⟩
    · obtain ⟨U,hu,hUV,hU,hI⟩ := regular_pair hf y (hs y ht) V hv
      rw [ht] at hI
      exact ⟨U,hu,hUV,cohomologyRestriction_contractible c hc A (U ⊓ B) U inf_le_left⟩
  have hB : cohomologyRestriction c hc A (⊤ ⊓ B) ⊤ inf_le_left p x=0 := by
    have aux : ∀ Z : Opens M, Z=B → cohomologyRestriction c hc A Z ⊤ le_top p x=0 := by
      rintro Z rfl
      exact hx
    exact aux _ (top_inf_eq B)
  obtain ⟨U,hU,hu,hz⟩ := vanishes_near_compact c hc A (f ⁻¹' Iic s) (hsub s)
    B ⊤ (subset_univ _) hl p x hB
  obtain ⟨b,hb,hb'⟩ := larger_lower hf.continuous hsub s U hu
  refine ⟨b,hb,?_⟩
  intro t ht
  have htu : lower f hf.continuous t ≤ U := fun _ hy ↦ hb' (lt_of_lt_of_le hy ht)
  rw [← cohomologyRestriction_comp c hc A _ U ⊤ htu hU,hz,map_zero]

include O K in
theorem sublevel_limit_zero (p : ℕ) (x : NativeOpenFlat.Cohomology c hc A ⊤ p) (s : ℝ)
    (h : ∀ t < s, cohomologyRestriction c hc A (lower f hf.continuous t) ⊤ le_top p x=0) :
    cohomologyRestriction c hc A (lower f hf.continuous s) ⊤ le_top p x=0 := by
  apply zero_of_compact_restrictions c hc A O K
  intro L hL hLs
  obtain ⟨b,hb,hLb⟩ := compact_below hf.continuous L hL s hLs
  have hbs : lower f hf.continuous b ≤ lower f hf.continuous s :=
    fun _ hy ↦ lt_trans hy hb
  exact ⟨_,hbs,hLb,(cohomologyRestriction_comp c hc A _ _ _ hbs le_top p x).trans (h b hb)⟩

include O K hsub in
theorem regular_sublevel_injective (a : ℝ)
    (ha : ∀ y, a ≤ f y → Surjective (mfderiv 𝓘(ℝ,Fin n → ℝ) 𝓘(ℝ,ℝ) f y)) (p : ℕ) :
    Injective (cohomologyRestriction c hc A (lower f hf.continuous a) ⊤ le_top p) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro x hx
  let P := fun s : ℝ ↦ cohomologyRestriction c hc A (lower f hf.continuous s) ⊤ le_top p x=0
  have hall : ∀ s, P s := by
    apply all_levels P a
    · intro s hs
      have hsa : lower f hf.continuous s ≤ lower f hf.continuous a := fun _ hy ↦ lt_of_lt_of_le hy hs
      unfold P
      rw [← cohomologyRestriction_comp c hc A _ _ _ hsa le_top,hx,map_zero]
    · exact sublevel_limit_zero c hc A O K f hf p x
    · intro s hs
      exact regular_sublevel_extension c hc A f hf hsub s
        (fun y hy ↦ ha y (hs.trans hy.ge)) p x
  apply zero_of_compact_restrictions c hc A O K
  intro L hL _
  obtain ⟨b,hb⟩ := compact_in_lower hf.continuous L hL
  exact ⟨lower f hf.continuous b,le_top,hb,hall b⟩

include O K hf hsub in
theorem core_of_bounded_critical_values
    (hcrit : BddAbove (f '' {x | ¬ Surjective (mfderiv 𝓘(ℝ,Fin n → ℝ) 𝓘(ℝ,ℝ) f x)})) :
    HasFiniteCore c hc A := by
  obtain ⟨b,hb⟩ := hcrit
  refine ⟨lower f hf.continuous (b+1),f ⁻¹' Iic (b+1),hsub _,fun _ h ↦ le_of_lt h,?_⟩
  apply regular_sublevel_injective c hc A O K f hf hsub
  intro y hy
  by_contra h
  have hle : f y≤b := hb ⟨y,h,rfl⟩
  linarith

end ANNS.NativeFixedIntegration
