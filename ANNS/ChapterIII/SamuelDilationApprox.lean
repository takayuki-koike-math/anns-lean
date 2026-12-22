module

public import ANNS.ChapterIII.SamuelDilationBasic

/-! # ANNS III.2.71–72. Comparison of errors before and after dilation -/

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

theorem Divided.dilate (h : Divided f ε n t₀ g) :
    dilation f ε t₀ = ε^n • g :=
  funext fun s => (h s).symm

theorem Divided.shift (h : Divided f ε n t₀ g) (t : Multiset ι) :
    dilation f ε (push t t₀) = ε^(n+t.card) • push t g := by
  rw [dilate_push,h.dilate,map_smul,add_comm,pow_add,mul_smul]

theorem Divided.at_degree (h : Divided f ε n t₀ g) (r : ε ∈ B⁰)
    (e : s.card = n) : g s = f (t₀ s) := by
  apply (mul_cancel_left_mem_nonZeroDivisors (pow_mem r n)).mp
  rw [h,e]

theorem Weight.dilate (h : Weight D k t₀) (t : ∀ a ∈ D, f a ∈ J) (ε : B) :
    Weight J k (dilation f ε t₀) := by
  have v : Ideal.map f D ≤ J := Ideal.map_le_iff_le_comap.mpr (fun a ha => t a ha)
  intro s
  apply Ideal.mul_mem_left
  have a := Ideal.mem_map_of_mem f (h s)
  rw [Ideal.map_pow] at a
  exact Ideal.pow_right_mono v _ a

theorem dilate_approx (t : ∀ a ∈ D, f a ∈ J)
    (q : ∀ y ∈ F, dilation f ε y ∈ M) (h : t₀ ∈ approx D F) :
    dilation f ε t₀ ∈ approx J M := by
  apply approx_iff.mpr
  intro k
  obtain ⟨y,a,b⟩ := approx_get h k
  apply near_iff.mpr
  refine ⟨_,q _ a,?_⟩
  rw [← map_sub]
  exact b.dilate t ε

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Samuel
