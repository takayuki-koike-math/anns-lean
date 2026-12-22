module

public import ANNS.ChapterIII.SamuelHorizontalShift

/-! # ANNS III.2.71–72. Stability of the span of monomial multiples of horizontal columns -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1140000
set_option synthInstance.maxHeartbeats 246000

namespace ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Samuel

open Set IsLocalRing
open scoped Classical nonZeroDivisors
open SurfaceDescent.Curve
variable {A B : Type} [CommRing A] [CommRing B] {D P Q I : Ideal A}
    {a x y : A} {ι σ : Type} {m n k d r : ℕ}
variable {α : ℂ →+* A} {β : ℂ →+* B} {f : A →+* B}
variable {s t u v : Multiset ι} {i j : ι}

variable {J : Ideal B} {b c ε : B} {g g₁ g₂ : Multiset ι → B} {t₀ : Multiset ι → A}
variable {L M N : Submodule B (Multiset ι → B)}
variable {G : σ → Multiset ι → B} {C C₁ : σ → Multiset ι → Prop} {p : σ → Multiset ι}
variable {F : Submodule A (Multiset ι → A)}
variable {T : Transport β ι}

namespace Transport

theorem pushVar_pool (h : g ∈ pool G) (i : ι) : pushVar i g ∈ pool G := by
  have e := pool_push h (i ::ₘ (0 : Multiset ι))
  rwa [push_step,push_zero] at e

theorem act_monomial (v : ∀ i j, T.act i (G j) = 0) (i : ι) (l : σ) (t : Multiset ι) :
    T.act i (push t (G l)) ∈ pool G := by
  induction t using Multiset.induction_on with
  | empty => rw [push_zero,v]; exact Submodule.zero_mem _
  | cons j t ih =>
    have e := pool_mem G l t
    rw [push_step,act_pushVar]
    refine Submodule.add_mem _ (Submodule.add_mem _ (pushVar_pool ih _)
      (Submodule.smul_mem _ _ (pushVar_pool e _))) ?_
    split
    · exact e
    exact Submodule.zero_mem _

theorem act_pool (v : ∀ i j, T.act i (G j) = 0) (h : g ∈ pool G) (i : ι) :
    T.act i g ∈ pool G := by
  refine Submodule.span_induction (p := fun y _ => T.act i y ∈ pool G) ?_ ?_ ?_ ?_ h
  · rintro _ ⟨l,t,_,rfl⟩
    exact act_monomial v _ _ _
  · rw [act_zero]
    exact Submodule.zero_mem _
  · intro y z _ _ a b
    rw [act_add]
    exact Submodule.add_mem _ a b
  · intro b y a t
    rw [act_mul]
    exact Submodule.sub_mem _ (Submodule.smul_mem _ _ t) ((pool G).smul_mem _ a)

end Transport

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Samuel
