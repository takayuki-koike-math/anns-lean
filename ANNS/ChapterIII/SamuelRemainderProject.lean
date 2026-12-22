module

public import ANNS.ChapterIII.SamuelDilationLeading

/-! # ANNS III.2.71–72. Taking the remainder along the transformed pivot columns -/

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

/-- Kill all designated coordinates by subtracting the corresponding columns. -/
def remainder (p : σ → Multiset ι) (G : σ → Multiset ι → B) :
    (Multiset ι → B) →ₗ[B] (Multiset ι → B) where
  toFun g := g - ∑ i, g (p i) • G i
  map_add' x y := by
    simp only [Pi.add_apply,add_smul,Finset.sum_add_distrib]
    abel
  map_smul' b x := by
    simp only [Pi.smul_apply,smul_eq_mul,mul_smul,RingHom.id_apply,smul_sub,
      Finset.smul_sum]

theorem remainder_apply (p : σ → Multiset ι) (G : σ → Multiset ι → B)
    (g : Multiset ι → B) : remainder p G g = g - ∑ i, g (p i) • G i := rfl

theorem remainder_column [DecidableEq σ] (e : ∀ i j, G j (p i) = if i = j then 1 else 0)
    (j : σ) : remainder p G (G j) = 0 := by
  simp [remainder_apply,e,ite_smul]

theorem remainder_span [DecidableEq σ] (e : ∀ i j, G j (p i) = if i = j then 1 else 0)
    (h : g ∈ Submodule.span B (range G)) : remainder p G g = 0 := by
  suffices q : Submodule.span B (range G) ≤ LinearMap.ker (remainder p G) from q h
  apply Submodule.span_le.mpr
  rintro _ ⟨j,rfl⟩
  exact remainder_column e j

theorem remainder_pool (h : g ∈ pool G) : remainder p G g ∈ pool G :=
  (pool G).sub_mem h (Submodule.sum_mem _ fun i _ =>
    (pool G).smul_mem (g (p i)) (pool_column G i))

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Samuel
