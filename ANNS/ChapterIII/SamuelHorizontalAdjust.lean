module

public import ANNS.ChapterIII.SamuelHorizontalImage

/-! # ANNS III.2.71–72. Correcting a single row without disturbing earlier rows -/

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

theorem pool_adjust (β : ℂ →+* B) (s : Multiset ι) (a : g ∈ pool G) :
    ∃ y ∈ pool G, y s = g 0 ∧ ∀ t : Multiset ι, t.card ≤ s.card → t ≠ s → y t = 0 := by
  obtain ⟨c,h,d⟩ := push_hit β 0 s
  obtain ⟨b,l⟩ := (h.dvd : c ∣ (1:B))
  refine ⟨_,pool_push ((pool G).smul_mem b a) s,?_,fun t u e => push_isolate u e _⟩
  have q := d (b • g)
  rwa [zero_add,Pi.smul_apply,smul_eq_mul,← mul_assoc,← l,one_mul] at q

theorem Transport.adjust (v : ∀ i j, T.act i (G j) = 0) (h : Preserves T J)
    (a : g ∈ pool G) (e : ∀ t : Multiset ι, t.card < s.card → g t ∈ J) :
    ∃ y ∈ pool G, y s ∈ J ∧ ∀ t : Multiset ι, t.card ≤ s.card → t ≠ s → y t = g t := by
  obtain ⟨x,w,l⟩ := Transport.through_image v h a e
  obtain ⟨z,p,d,b⟩ := pool_adjust β s w
  refine ⟨_,(pool G).sub_mem a p,?_,fun t u q => ?_⟩
  · rwa [Pi.sub_apply,d]
  rw [Pi.sub_apply,b t u q,sub_zero]

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Samuel
