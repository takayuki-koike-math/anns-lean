module

public import ANNS.ChapterIII.SamuelFrameDiagonal

/-! # ANNS III.2.71–72. Complex residue values and finite jet indices -/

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

/-- Finite set of indices of derivatives through order k. -/
abbrev Cut (ι : Type) (k : ℕ) := {s : Multiset ι // s.card ≤ k}

instance cutFinite [Fintype ι] : Fintype (Cut ι k) :=
  Fintype.ofInjective (fun s i => (⟨Multiset.count i s.val,
    Nat.lt_succ_of_le ((Multiset.count_le_card _ _).trans s.property)⟩ : Fin (k+1)) :
      Cut ι k → ι → Fin (k+1)) (by
    intro s t h
    exact Subtype.ext (Multiset.ext.mpr (fun i => congrArg Fin.val (congrFun h i))))

variable [IsLocalRing A]

def residueEquiv (c : Coeff α) : ℂ ≃+* ResidueField A :=
  RingEquiv.ofBijective ((residue A).comp α) (by
    refine ⟨RingHom.injective _,?_⟩
    intro z
    obtain ⟨a,rfl⟩ := residue_surjective z
    obtain ⟨u,e⟩ := c a
    refine ⟨u,?_⟩
    rw [← residue_eq_zero_iff,map_sub,sub_eq_zero] at e
    exact e.symm)

def value (c : Coeff α) : A →+* ℂ :=
  (residueEquiv c).symm.toRingHom.comp (residue A)

theorem value_zero (c : Coeff α) (a : A) :
    value c a = 0 ↔ a ∈ maximalIdeal A := by
  rw [← residue_eq_zero_iff]
  exact map_eq_zero_iff _ (residueEquiv c).symm.injective

theorem value_const (c : Coeff α) (z : ℂ) : value c (α z) = z :=
  (residueEquiv c).symm_apply_apply z

theorem value_eq (c : Coeff α) (a : A) (z : ℂ) :
    value c a = z ↔ a - α z ∈ maximalIdeal A := by
  rw [← value_zero c,map_sub,value_const,sub_eq_zero]

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Samuel
