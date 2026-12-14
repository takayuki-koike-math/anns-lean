module

public import ANNS.ChapterI.BoundaryInterpolation

/-! # Exercise I.7 for every nonempty open subset of C

The Appendix's interpolation-ideal argument is completed using a boundary pole
instead of Riemann mapping. In fact, neither connectedness nor simple
connectedness is needed. The explicit entire-function example is also retained.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set Function

namespace ANNS.HolomorphicFunctionRing

theorem exists_interpolation {U : Set ℂ} (hU : IsOpen U) (hne : U.Nonempty) :
    ∃ p : ℕ → U,∃ c : ℕ → ring U,
      (∀ n,evaluation (p n) (c n)=1) ∧
      (∀ n m,m ≠ n → evaluation (p m) (c n)=0) := by
  by_cases he : U=univ
  · let p : ℕ → U := fun n ↦ ⟨(n : ℂ),by simp [he]⟩
    let c : ℕ → ring U := fun n ↦ ofEntire (EntireNonNoetherian.cardinal (n : ℤ))
    refine ⟨p,c,?_,?_⟩
    · intro n
      change (EntireNonNoetherian.cardinal (n : ℤ)).1 (n : ℂ)=1
      have h := EntireNonNoetherian.cardinal_self (n : ℤ)
      change (EntireNonNoetherian.cardinal (n : ℤ)).1 ((n : ℤ) : ℂ)=1 at h
      simpa only [Int.cast_natCast] using h
    · intro n m hmn
      change (EntireNonNoetherian.cardinal (n : ℤ)).1 (m : ℂ)=0
      have h := EntireNonNoetherian.cardinal_other (n := (n : ℤ)) (m := (m : ℤ))
        (by exact_mod_cast hmn)
      change (EntireNonNoetherian.cardinal (n : ℤ)).1 ((m : ℤ) : ℂ)=0 at h
      simpa only [Int.cast_natCast] using h
  · obtain ⟨a,_,b,hb,hab,hball⟩ := BoundaryInterpolation.exists_pole_data hU hne he
    let p : ℕ → U := fun n ↦
      ⟨BoundaryInterpolation.point a b n,hball (BoundaryInterpolation.point_mem_ball hab n)⟩
    let c : ℕ → ring U := fun n ↦ ofDifferentiableOn
      ((EntireNonNoetherian.cardinal (n : ℤ)).1 ∘ BoundaryInterpolation.coordinate a b)
      ((EntireNonNoetherian.cardinal (n : ℤ)).2.comp_differentiableOn
        (BoundaryInterpolation.differentiableOn_coordinate hb))
    refine ⟨p,c,?_,?_⟩
    · intro n
      change (EntireNonNoetherian.cardinal (n : ℤ)).1
        (BoundaryInterpolation.coordinate a b (BoundaryInterpolation.point a b n))=1
      rw [BoundaryInterpolation.coordinate_point hab]
      have h := EntireNonNoetherian.cardinal_self (n : ℤ)
      change (EntireNonNoetherian.cardinal (n : ℤ)).1 ((n : ℤ) : ℂ)=1 at h
      simpa only [Int.cast_natCast] using h
    · intro n m hmn
      change (EntireNonNoetherian.cardinal (n : ℤ)).1
        (BoundaryInterpolation.coordinate a b (BoundaryInterpolation.point a b m))=0
      rw [BoundaryInterpolation.coordinate_point hab]
      have h := EntireNonNoetherian.cardinal_other (n := (n : ℤ)) (m := (m : ℤ))
        (by exact_mod_cast hmn)
      change (EntireNonNoetherian.cardinal (n : ℤ)).1 ((m : ℤ) : ℂ)=0 at h
      simpa only [Int.cast_natCast] using h

theorem exists_non_finitely_generated_ideal {U : Set ℂ} (hU : IsOpen U) (hne : U.Nonempty) :
    ∃ I : Ideal (ring U),¬ I.FG := by
  obtain ⟨p,c,hself,hother⟩ := exists_interpolation hU hne
  exact ⟨EvaluationIdeal.finiteSupport (fun n ↦ evaluation (p n)),
    EvaluationIdeal.not_fg _ c (fun n ↦ by rw [hself]; exact one_ne_zero) hother⟩

/-- Exercise I.7, with the stronger conclusion for every nonempty open domain. -/
theorem not_noetherian {U : Set ℂ} (hU : IsOpen U) (hne : U.Nonempty) :
    ¬ IsNoetherianRing (ring U) := by
  obtain ⟨I,hI⟩ := exists_non_finitely_generated_ideal hU hne
  intro h
  let := h
  exact hI (IsNoetherian.noetherian _)

end ANNS.HolomorphicFunctionRing
