module

public import ANNS.ChapterIII.SamuelTransportLift

/-! # ANNS III.2.71–72. Accumulation of the exceptional factor in a chain -/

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

variable {J : Ideal B} {b c ε : B} {g g₁ g₂ : Multiset ι → B}
variable {w : Transport β ι}

variable {C : Type} [CommRing C] {γ : ℂ →+* C} {f₂ : B →+* C} {τ : C}

theorem log_comp (l : LogLift α β f ε) (r : LogLift β γ f₂ τ)
    (d : f₂ ε ∈ nonZeroDivisors C) :
    LogLift α γ (f₂.comp f) (f₂ ε * τ) := by
  refine ⟨mul_mem d r.regular,?_⟩
  intro p
  obtain ⟨q,⟨a,e⟩,u⟩ := l.lift p
  obtain ⟨v,⟨b,g⟩,t⟩ := r.lift q
  refine ⟨v,⟨b + τ * f₂ a,?_⟩,?_⟩
  · rw [v.mul,g,t,e,map_mul]
    ring
  intro x
  rw [RingHom.comp_apply,RingHom.comp_apply,t,u,map_mul]
  ring

theorem log_equiv (e : A ≃+* B) (p : ∀ z, e (α z) = β z) :
    LogLift α β e.toRingHom 1 := by
  refine ⟨one_mem _,?_⟩
  intro q
  let h z : e.symm (β z) = α z := by rw [← p,RingEquiv.symm_apply_apply]
  refine ⟨q.pull e.symm h,one_dvd _,fun a => ?_⟩
  rw [one_mul]
  apply e.symm.injective
  rw [FieldDer.pull_apply]
  simp

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Samuel
