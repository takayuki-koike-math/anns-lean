module

public import ANNS.ChapterIII.SamuelRecoverImprove

/-! # ANNS III.2.71–72. At the original point the marker detects the truncated ranks -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 620000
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

theorem Passage.identity (α : ℂ →+* A) (I : Ideal A) :
    Passage α α (RingHom.id A) I I 1 := by
  refine ⟨fun _ => rfl,inferInstance,log_equiv (RingEquiv.refl A) (fun _ => rfl),
    ?_,fun _ => Function.bijective_id⟩
  simp [Saturates]

variable [IsLocalRing A] [IsNoetherianRing A] [Fintype ι] (w : Axes α ι)

theorem Threshold.start (I : Ideal A) (H : ℕ → ℕ) (k : ℕ) :
    Threshold w I H k (RingHom.id A) 1 ⊤ := by
  intro σ _ p z _ _
  simp [Clears]
  rw [← Ideal.one_eq_top,one_pow,Ideal.one_eq_top]
  trivial

theorem Threshold.base_iff (o : MonomialOrder ι) (a : AtLeast (profile α I) H) :
    Threshold w I H k (RingHom.id A) 1 (maximalIdeal A) ↔
      ∀ i, i ≤ k → H i = profile α I i :=
  ⟨fun h => Threshold.origin h o a (.inr le_rfl),
    fun e => (Passage.identity α I).recover w (Threshold.start w I H k) a o e⟩

theorem Threshold.base (o : MonomialOrder ι) (I : Ideal A) (k : ℕ) :
    Threshold w I (profile α I) k (RingHom.id A) 1 (maximalIdeal A) :=
  (Threshold.base_iff w o (AtLeast.pointwise le_rfl)).mpr fun _ _ => rfl

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Samuel
