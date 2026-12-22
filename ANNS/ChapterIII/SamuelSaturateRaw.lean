module

public import ANNS.ChapterIII.SamuelHorizontalFinite

/-! # ANNS III.2.71–72. Unnormalized Taylor columns cover the pullback ideal at the constant row -/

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
variable {H H₁ : ℕ → ℕ} {N : Set (Multiset ι)} {ν : σ → ℕ}

variable {L J : Ideal B} {b c ε : B}

variable [IsLocalRing A] [IsNoetherianRing A] [Fintype ι]
variable {w : Axes α ι} {p : σ → Multiset ι} {z : σ → A}
variable {o : MonomialOrder ι}
variable {Z : Positions (w.diagram o I) k → A}
variable [IsLocalRing B]
variable {G : Positions (w.diagram o I) k → Multiset ι → B}
variable {T : Transport β ι}

/-- Taylor arrays coming directly from the ideal before normalization. -/
def raw (w : Axes α ι) (I : Ideal A) (f : A →+* B) (ε : B) (a : I) :=
  scaled w f ε a.val

omit [IsLocalRing B] in
theorem raw_constant (w : Axes α ι) (ε : B) (e : b ∈ I.map f) :
    ∃ g ∈ pool (raw w I f ε), g 0 = b := by
  let eval : (Multiset ι → B) →ₗ[B] B := LinearMap.proj 0
  let Q : Ideal B := (pool (raw w I f ε)).map eval
  suffices v : I.map f ≤ Q by
    obtain ⟨y,h,t⟩ := Submodule.mem_map.mp (v e)
    exact ⟨y,h,t⟩
  apply Ideal.map_le_iff_le_comap.mpr
  intro a ha
  apply Submodule.mem_map.mpr
  refine ⟨_,pool_column (raw w I f ε) ⟨a,ha⟩,?_⟩
  change ε^(0 : Multiset ι).card * f a = f a
  rw [Multiset.card_zero,pow_zero,one_mul]

theorem Dilated.raw_le (a₀ : Dilated w β f I J ε o k Z G) :
    pool (raw w I f ε) ≤ approx (maximalIdeal B) (pool G) := by
  apply shift_le
  intro i t _
  exact push_approx (a₀.scaled_mem i.property) t (fun _ h => pool_push h t)

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Samuel
