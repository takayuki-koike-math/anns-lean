module

public import ANNS.ChapterIII.SamuelJetField

/-! # ANNS III.2.71–72. Evaluation of all finite jets of an ideal -/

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

namespace Axes

def entry (s : Multiset ι) (a : A) := value w.coeff (w.op s a)

def row (k : ℕ) (a : A) (s : Cut ι k) : ℂ := w.entry s.val a

theorem entry_zero (s : Multiset ι) (a : A) :
    w.entry s a = 0 ↔ w.op s a ∈ maximalIdeal A :=
  value_zero w.coeff _

theorem row_zero (a : A) :
    w.row k a = 0 ↔ a ∈ maximalIdeal A ^ (k+1) := by
  rw [w.test,funext_iff]
  exact ⟨fun h s hs => (w.entry_zero s a).mp (h ⟨s,hs⟩),
    fun h s => (w.entry_zero s.val a).mpr (h _ s.property)⟩

theorem row_add (k : ℕ) (a b : A) :
    w.row k (a+b) = w.row k a + w.row k b := by
  ext s
  simp only [row,entry,w.add,map_add,Pi.add_apply]

theorem row_scale (k : ℕ) (z : ℂ) (a : A) :
    w.row k (α z * a) = z • w.row k a := by
  ext s
  simp only [row,entry,w.scale,map_mul,value_const,Pi.smul_apply,smul_eq_mul]

def rows (I : Ideal A) (k : ℕ) : Submodule ℂ (Cut ι k → ℂ) where
  carrier := w.row k '' I
  zero_mem' := ⟨0,Ideal.zero_mem _,(w.row_zero _).mpr (Ideal.zero_mem _)⟩
  add_mem' := by
    rintro _ _ ⟨a,ha,rfl⟩ ⟨b,hb,rfl⟩
    exact ⟨a+b,I.add_mem ha hb,w.row_add _ _ _⟩
  smul_mem' := by
    rintro z _ ⟨a,ha,rfl⟩
    exact ⟨α z * a,Ideal.mul_mem_left _ _ ha,w.row_scale _ _ _⟩

theorem mem_rows {b : Cut ι k → ℂ} :
    b ∈ w.rows I k ↔ ∃ a ∈ I, w.row k a = b := Iff.rfl

end Axes

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Samuel
