module

public import ANNS.ChapterIII.SamuelJetRows

/-! # ANNS III.2.71–72. An intrinsic rank independent of coordinates -/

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

/-- Dimension of the image of the ideal in the ambient jet algebra.
Its complement in the dimension of the full jet algebra is the Hilbert–Samuel function. -/
def profile (α : ℂ →+* A) (I : Ideal A) (k : ℕ) : ℕ :=
  letI := α.toAlgebra
  Module.finrank ℂ (LinearMap.range
    (((Ideal.Quotient.mkₐ ℂ (maximalIdeal A ^ (k+1))).toLinearMap).comp
      (I.restrictScalars ℂ).subtype))

theorem Axes.rank (I : Ideal A) (k : ℕ) :
    Module.finrank ℂ (w.rows I k) = profile α I k := by
  let _ := α.toAlgebra
  let g : A →ₗ[ℂ] (Cut ι k → ℂ) :=
    { toFun := w.row k
      map_add' := w.row_add k
      map_smul' := w.row_scale k }
  let l := g.comp (I.restrictScalars ℂ).subtype
  let r := (Ideal.Quotient.mkₐ ℂ (maximalIdeal A ^ (k+1))).toLinearMap.comp
    (I.restrictScalars ℂ).subtype
  have t : l.range = w.rows I k := by
    ext b
    rw [w.mem_rows,LinearMap.mem_range]
    exact ⟨fun ⟨a,e⟩ => ⟨a.val,a.property,e⟩,fun ⟨a,h,e⟩ => ⟨⟨a,h⟩,e⟩⟩
  have e : l.ker = r.ker := by
    ext a
    change w.row k a.val = 0 ↔ Ideal.Quotient.mk _ a.val = 0
    rw [w.row_zero,Ideal.Quotient.eq_zero_iff_mem]
  rw [← t,← l.quotKerEquivRange.finrank_eq,e,r.quotKerEquivRange.finrank_eq]
  rfl

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Samuel
