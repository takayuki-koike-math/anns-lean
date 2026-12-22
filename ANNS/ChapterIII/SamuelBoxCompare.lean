module

public import ANNS.ChapterIII.SamuelBoxCount

/-! # ANNS III.2.71–72. Rank comparison with the equality case -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2280000
set_option synthInstance.maxHeartbeats 246000

namespace ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Samuel

open Set IsLocalRing
open scoped Classical nonZeroDivisors
open SurfaceDescent.Curve
variable {A B : Type} [CommRing A] [CommRing B] {D P Q I : Ideal A}
    {a x y : A} {ι σ : Type} {m n k d r : ℕ}
variable {α : ℂ →+* A} {β : ℂ →+* B} {f : A →+* B}
variable {s t u v : Multiset ι} {i j : ι}

/-- The source of both observations need not be finite-dimensional. -/
theorem compare_observations {V Y Z : Type} [AddCommGroup V] [AddCommGroup Y] [AddCommGroup Z]
    [Module ℂ V] [Module ℂ Y] [Module ℂ Z] [Module.Finite ℂ Y] [Module.Finite ℂ Z]
    (p : V →ₗ[ℂ] Y) (q : V →ₗ[ℂ] Z) (s : Function.Surjective q)
    (e : ∀ x, p x = 0 → q x = 0) :
    Module.finrank ℂ Z ≤ Module.finrank ℂ Y ∧
      (Module.finrank ℂ Y ≤ Module.finrank ℂ Z → ∀ x, q x = 0 → p x = 0) := by
  obtain ⟨g,t⟩ := q.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr s)
  have a (z) : q (g z) = z := DFunLike.congr_fun t _
  have i : Function.Injective (p.comp g) := by
    intro y z h
    have m := e (g y-g z) (by rw [map_sub]; exact sub_eq_zero.mpr h)
    rwa [map_sub,a,a,sub_eq_zero] at m
  have r := LinearMap.finrank_le_finrank_of_injective i
  refine ⟨r,fun h x b => ?_⟩
  have u := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (r.antisymm h)).mp i
  obtain ⟨z,hz⟩ := u (p x)
  change p (g z) = p x at hz
  have m := e (g z - x) (by rw [map_sub,hz,sub_self])
  rw [map_sub,a,b,sub_zero] at m
  rw [← hz,m,map_zero,map_zero]

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Samuel
