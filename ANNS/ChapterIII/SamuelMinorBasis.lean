module

public import ANNS.ChapterIII.SamuelMinorBound

/-! # ANNS III.2.71–72. The existence of a maximal unit minor -/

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

variable [IsLocalRing A] [IsNoetherianRing A] [Fintype ι]
variable (w : Axes α ι)
variable [Fintype σ] {p : σ → Multiset ι} {z : σ → A}

namespace Axes

theorem pivot_unit (p : σ → Multiset ι) (z : σ → A)
    (h : ∀ i j, w.entry (p i) (z j) = if i = j then 1 else 0) :
    IsUnit (w.table p z).det := by
  have e : w.values p z = 1 :=
    Matrix.ext fun i j => (h i j).trans Matrix.one_apply.symm
  rw [w.minor_unit,e]
  exact isUnit_one

variable (o : MonomialOrder ι)
include o in
theorem exists_basis_minor (I : Ideal A) (k : ℕ) :
    ∃ (σ : Type) (_inst : Fintype σ) (p : σ → Multiset ι) (z : σ → A),
      Fintype.card σ = profile α I k ∧ (∀ i, (p i).card ≤ k) ∧
      (∀ j, z j ∈ I) ∧ IsUnit (w.table p z).det := by
  obtain ⟨a,h,e⟩ := w.pivots o I k
  let p : Positions (w.diagram o I) k → Multiset ι := fun s => s.val.val
  refine ⟨Positions (w.diagram o I) k,inferInstance,p,a,
    congrFun (w.profile_eq o I).symm _,fun i => i.val.property,h,?_⟩
  apply w.pivot_unit
  intro i j
  exact (e j i).trans (by split_ifs <;> rfl)

theorem no_minor (hp : ∀ i, (p i).card ≤ k) (hz : ∀ j, z j ∈ I)
    (h : profile α I k < Fintype.card σ) :
    (w.table p z).det ∈ maximalIdeal A :=
  show ¬ IsUnit _ from fun t => h.not_ge (w.minor_rank hp hz t)

end Axes

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Samuel
