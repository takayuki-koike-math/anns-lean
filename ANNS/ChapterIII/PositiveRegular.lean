module

public import ANNS.ChapterIII.RecoverPositive
public import ANNS.ChapterIII.RegularWedge

/-! # ANNS III.1.5–7. A smooth form is semipositive iff its regular current is -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 395000

namespace ANNS.ChapterIII.Bidegree

open Complex
open scoped ComplexConjugate Classical

open ComplexTangent TopologicalSpace Filter Set
open scoped ContDiff Topology
open scoped TensorProduct

open MeasureTheory Matrix Positivity
open scoped ComplexOrder Matrix

variable {n p q : ℕ} {Ω : Opens (H n)}

variable (μ : Measure (H n)) [IsLocallyFiniteMeasure μ] [μ.IsOpenPosMeasure]
    {κ : Type} [Fintype κ] {a : H n → Matrix κ κ ℂ}

/-- The wedge test by variable forms and measures agrees with pointwise weak
positivity on smooth input. The reference measure can be the coordinate volume
or any locally finite measure positive on nonempty open sets. -/
theorem regularCurrent_iff (b : Fin p ⊕ Fin q ≃ Fin n)
    (R : κ → Matrix (Fin p) (Fin n) ℂ) (ha : SmoothMatrix Ω a) :
    SemipositiveCurrent b R (regularMatrix μ Ω a) ↔
      ∀ x ∈ Ω, WeaklyPositive b R (a x) := by
  constructor
  · intro h x hx M
    have hM : SmoothRows Ω (fun _ ↦ M) := fun _ _ ↦ contDiffOn_const
    have ht := h _ hM
    rw [regularWedge μ b R ha hM,
      regular_positive_iff μ (smooth_wedgeCoeff b R ha hM)] at ht
    exact ht x hx
  · intro h A hA
    rw [regularWedge μ b R ha hA, regular_positive_iff μ (smooth_wedgeCoeff b R ha hA)]
    exact fun x hx ↦ h x hx (A x)

theorem definition_1_5_regular (hp : p ≤ n)
    (R : κ → Matrix (Fin p) (Fin n) ℂ) (ha : SmoothMatrix Ω a) :
    SemipositiveCurrent (Positivity.split hp) R (regularMatrix μ Ω a) ↔
      ∀ x ∈ Ω, SemipositiveAt (n-p) (ppForm R (a x)) := by
  rw [regularCurrent_iff μ _ R ha]
  simp only [Positivity.lemma_1_7,test_iff (Nat.add_sub_of_le hp)]

theorem regularCurrent_one (hn : 1 ≤ n) {g : H n → OneOne.Mat n}
    (hg : SmoothMatrix Ω g) (hr : ∀ x ∈ Ω, (g x).IsHermitian) :
    SemipositiveCurrent (Positivity.split hn) OneOne.singleRow (regularMatrix μ Ω g) ↔
      ∀ x ∈ Ω, (g x).PosSemidef := by
  rw [definition_1_5_regular μ hn _ hg]
  exact forall_congr' fun x ↦ forall_congr' fun hx ↦ lemma_1_7_iii hn (hr x hx)

end ANNS.ChapterIII.Bidegree
