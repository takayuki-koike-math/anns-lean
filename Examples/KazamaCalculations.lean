import ANNS.ChapterIII.KazamaCalculations

set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 240000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

noncomputable section

open TopologicalSpace ANNS.ChapterIII ANNS.ChapterIII.Kazama
open ANNS.ChapterIII.Kazama.Suspension
variable {a u : ℂ} (A : Windows a) (hu : ‖u‖ = 1) {U V : Opens ℂ}
    (c : Circular U) (d : Circular V) (h : V ≤ U)

example : IsOpenQuotientMap (ontoDomain A hu c) := quotient_map A hu c
example : (restrictedAtlas A hu U).Pure 2 := restricted_pure A hu U

example : H0 A (c hu) ≃L[ℂ] Fixed (c hu) := zeroIso A c hu
example : One A (c hu) ≃L[ℂ] Coker (c hu) := oneIso A c hu

example (x : One A (c hu)) :
    oneIso A d hu (restrictOne A (c hu) (d hu) h x) =
    res (c hu) (d hu) h (oneIso A c hu x) := one_natural A c hu d h x

example {θ : ℝ} (hi : Irrational θ) (hn : ¬ Bound (phase θ)) :
    ¬ T2Space (One A (circular_star (phase_norm θ))) ∧
    ¬ FiniteDimensional ℂ (One A (circular_star (phase_norm θ))) :=
  (one_dichotomy A hi).2 hn

example (hb : Bound u) : Limit hu false ≃ₗ[ℂ] Limit hu true := punctureIso hu hb
example (hb : Bound u) (x : Limit hu false) :
    limitIso hu true hb (puncture hu x) = limitIso hu false hb x := iso_puncture hu hb x
