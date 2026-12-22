module

public import ANNS.ChapterIII.SamuelDiagramProject

/-! # ANNS III.2.71–72. Triangular interpolation in a finite coordinate set -/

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

/-- Successive correction at the first nonmatching coordinate. -/
theorem triangular {τ : Type*} {V : Type} [Finite ι] [AddCommGroup V] [Module ℂ V]
    [LinearOrder τ] (u : ι → τ) (hu : Function.Injective u) (g : V →ₗ[ℂ] (ι → ℂ))
    (p : ∀ i, ∃ a, g a i ≠ 0 ∧ ∀ j, u j < u i → g a j = 0) : Function.Surjective g := by
  intro b
  by_contra h
  let W := {i | ∃ a, g a i ≠ b i ∧ ∀ j, u j < u i → g a j = b j}
  have v (a : V) : ∃ i ∈ W, g a i ≠ b i ∧ ∀ j, u j < u i → g a j = b j := by
    have r : {i | g a i ≠ b i}.Nonempty := Function.ne_iff.mp (fun e => h ⟨a,e⟩)
    obtain ⟨i,e,q⟩ := exists_min_image _ u (toFinite _) r
    have s : ∀ j, u j < u i → g a j = b j :=
      fun j t => Classical.byContradiction fun z => t.not_ge (q j z)
    exact ⟨i,⟨a,e,s⟩,e,s⟩
  obtain ⟨i,hi,_⟩ := v 0
  obtain ⟨t,⟨a,_,q⟩,r⟩ := exists_max_image W u (toFinite _) ⟨i,hi⟩
  obtain ⟨c,hc,m⟩ := p t
  let z := (b t - g a t) / g c t
  obtain ⟨j,hj,e,_⟩ := v (a + z • c)
  apply e
  rw [map_add,map_smul,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  rcases (r j hj).lt_or_eq with l|l
  · rw [m _ l,mul_zero,add_zero,q _ l]
  obtain rfl := hu l
  rw [show z * g c j = _ from div_mul_cancel₀ _ hc]
  abel

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Samuel
