module

public import ANNS.ChapterIII.SamuelMapComparison

/-! # ANNS III.2.71–72. A unit minor bounds the dimension from below -/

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

def table (p : σ → Multiset ι) (z : σ → A) : Matrix σ σ A :=
  Matrix.of fun i j => w.op (p i) (z j)

def values (p : σ → Multiset ι) (z : σ → A) : Matrix σ σ ℂ :=
  Matrix.of fun i j => w.entry (p i) (z j)

theorem map_table (p : σ → Multiset ι) (z : σ → A) :
    (value w.coeff).mapMatrix (w.table p z) = w.values p z := rfl

theorem minor_unit (p : σ → Multiset ι) (z : σ → A) :
    IsUnit (w.table p z).det ↔ IsUnit (w.values p z) := by
  rw [Matrix.isUnit_iff_isUnit_det,← w.map_table,← RingHom.map_det,isUnit_iff_ne_zero,ne_eq,
    value_zero]
  exact not_not.symm

theorem minor_rank (hp : ∀ i, (p i).card ≤ k) (hz : ∀ j, z j ∈ I)
    (h : IsUnit (w.table p z).det) : Fintype.card σ ≤ profile α I k := by
  let g : w.rows I k →ₗ[ℂ] (σ → ℂ) :=
    { toFun := fun a i => a.val ⟨p i,hp i⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have b : Function.Surjective g := by
    intro v
    obtain ⟨c,rfl⟩ := Matrix.mulVec_surjective_iff_isUnit.mpr ((w.minor_unit p z).mp h) v
    let a j : w.rows I k := ⟨w.row k (z j),z j,hz j,rfl⟩
    refine ⟨∑ j, c j • a j,?_⟩
    rw [map_sum]
    simp only [map_smul]
    funext i
    rw [Finset.sum_apply,Matrix.mulVec,dotProduct]
    exact Finset.sum_congr rfl fun j _ => mul_comm (c j) (w.entry (p i) (z j))
  rw [← w.rank,← Module.finrank_pi ℂ]
  exact LinearMap.finrank_le_finrank_of_surjective b

end Axes

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Samuel
