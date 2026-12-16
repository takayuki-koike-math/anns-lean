module

public import ANNS.ChapterIII.RegularOrder

/-! # ANNS III.1.30. A simultaneous change of coordinates for finitely many germs -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000

namespace ANNS.ChapterIII.Weierstrass
open Filter Polynomial
open scoped Topology Classical
open Oka (HolGerm germAt)
open Oka.HolGerm
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]
    {N : ℕ} {P Q : Polynomial (HolGerm V)} {f g : HolGerm (V × ℂ)}

theorem linearEquiv_axis (L : (V × ℂ) ≃L[ℂ] (V × ℂ)) (f : HolGerm (V × ℂ)) :
    axis (linearEquiv L f) =ᶠ[𝓝 0] fun w ↦ f.representative (L (0,w)) := by
  apply axis_congr (F := fun z ↦ f.representative (L z))
  change _ = f.val.compTendsto L (linear_tendsto_zero L)
  rw [← f.representative_germ]
  rfl

theorem regular_some_iff (f : HolGerm (V × ℂ)) :
    (∃ N, Regular f N) ↔ ¬ ∀ᶠ w in 𝓝 (0 : ℂ), axis f w = 0 := by
  constructor
  · rintro ⟨N,h⟩
    exact h.nonvanishing
  · intro h
    exact ⟨_,(Nat.cast_analyticOrderNatAt (mt analyticOrderAt_eq_top.mp h)).symm⟩

/-- The coordinate change acts by pullback along a continuous complex linear equivalence. -/
theorem lemma_1_30 (h : f ≠ 0) :
    ∃ (L : (V × ℂ) ≃L[ℂ] (V × ℂ)) (N : ℕ), Regular (linearEquiv L f) N := by
  obtain ⟨L,hL⟩ := Oka.regular_direction_of_nonzero_germ f h
  exact ⟨L,(regular_some_iff _).mpr
    (fun e ↦ hL ((linearEquiv_axis L f).symm.trans e))⟩

theorem lemma_1_30_family {ι : Type} [Fintype ι] (a : ι → HolGerm (V × ℂ)) :
    ∃ L : (V × ℂ) ≃L[ℂ] (V × ℂ), ∀ i, a i ≠ 0 → ∃ N, Regular (linearEquiv L (a i)) N := by
  obtain ⟨L,hL⟩ := Oka.simultaneous_regular_direction (fun i ↦ (a i).representative)
    (fun i ↦ (a i).representative_analytic)
  refine ⟨L,fun i hi ↦ (regular_some_iff _).mpr ?_⟩
  have e : ofFun _ (a i).representative_analytic = a i := Subtype.ext (a i).representative_germ
  exact fun h ↦ hL i (e.symm ▸ hi) ((linearEquiv_axis L (a i)).symm.trans h)

end ANNS.ChapterIII.Weierstrass
