module

public import ANNS.ChapterIII.SamuelRemainderProject

/-! # ANNS III.2.71–72. Taking the remainder preserves total weight and removes the low columns -/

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
open scoped Pointwise
variable [Fintype σ]

theorem remainder_weight (e : ∀ i, Weight J (p i).card (G i)) (h : Weight J n g) :
    Weight J n (remainder p G g) := by
  apply h.sub
  apply error_iff.mp
  apply Submodule.sum_mem
  intro i _
  exact ((e i).scale (h (p i))).mono (by omega)

theorem remainder_band [DecidableEq σ] (e : ∀ i j, G j (p i) = if i = j then 1 else 0)
    (h : g ∈ band G ε k) :
    remainder p G g ∈ ε^(k+1) • pool G := by
  obtain ⟨x,a,y,t,rfl⟩ := Submodule.mem_sup.mp h
  obtain ⟨z,v,rfl⟩ := (Submodule.mem_smul_pointwise_iff_exists y _ _).mp t
  rw [map_add,remainder_span e a,zero_add,map_smul]
  exact (Submodule.mem_smul_pointwise_iff_exists _ _ _).mpr ⟨_,remainder_pool v,rfl⟩

theorem remainder_approx [DecidableEq σ] (e : ∀ i j, G j (p i) = if i = j then 1 else 0)
    (v : ∀ i, Weight J (p i).card (G i)) (h : g ∈ approx J (band G ε k)) :
    remainder p G g ∈ approx J (ε^(k+1) • pool G) := by
  apply approx_iff.mpr
  intro n
  obtain ⟨y,a,b⟩ := approx_get h n
  apply near_iff.mpr
  exact ⟨_,remainder_band e a,by rw [← map_sub]; exact remainder_weight v b⟩

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Samuel
