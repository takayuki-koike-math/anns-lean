module

public import ANNS.ChapterI.ComplexTorusCoordinates

/-! # I.8.38: the standard complex integer lattice

The real coordinate quotient uses precisely the real and imaginary parts
of each complex coordinate. Integer real and imaginary translations thus
vanish in the torus quotient.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set Function MeasureTheory

namespace ANNS.ComplexTorus

theorem coordinates_real {n : ℕ} (x : WeakWirtinger.Space n) (j : Fin n) :
    coordinates n x (indexEquiv n ⟨j,0⟩)=(x j).re := by
  change ((realBasis n).repr x).ofLp (indexEquiv n ⟨j,0⟩)=_
  rw [OrthonormalBasis.repr_apply_apply]
  simp only [realBasis,OrthonormalBasis.reindex_apply,Equiv.symm_apply_apply,
    WirtingerSobolev.realBasis_zero]
  simp [WeakWirtinger.realDirection,PiLp.inner_apply,real_inner_eq_re_inner,apply_ite]

theorem coordinates_imag {n : ℕ} (x : WeakWirtinger.Space n) (j : Fin n) :
    coordinates n x (indexEquiv n ⟨j,1⟩)=(x j).im := by
  change ((realBasis n).repr x).ofLp (indexEquiv n ⟨j,1⟩)=_
  rw [OrthonormalBasis.repr_apply_apply]
  simp only [realBasis,OrthonormalBasis.reindex_apply,Equiv.symm_apply_apply,
    WirtingerSobolev.realBasis_one]
  simp [WeakWirtinger.imagDirection,PiLp.inner_apply,real_inner_eq_re_inner,apply_ite]

def latticeVector {n : ℕ} (a b : Fin n → ℤ) : WeakWirtinger.Space n :=
  WithLp.toLp 2 (fun j ↦ (a j : ℂ)+(b j : ℂ)*Complex.I)

theorem lattice_quotient_zero {n : ℕ} (a b : Fin n → ℤ) : quotient n (latticeVector a b)=0 := by
  ext k
  obtain ⟨⟨j,i⟩,rfl⟩ := (indexEquiv n).surjective k
  fin_cases i
  · change ((coordinates n (latticeVector a b) (indexEquiv n ⟨j,0⟩) : ℝ) : AddCircle (1 : ℝ))=0
    rw [coordinates_real]
    simp [latticeVector]
  · change ((coordinates n (latticeVector a b) (indexEquiv n ⟨j,1⟩) : ℝ) : AddCircle (1 : ℝ))=0
    rw [coordinates_imag]
    simp [latticeVector]

theorem lift_periodic {n : ℕ} (f : TorusL2.Torus (2*n) → ℂ)
    (a b : Fin n → ℤ) (x : WeakWirtinger.Space n) :
    lift f (x+latticeVector a b)=lift f x := by
  simp only [lift,Function.comp_apply,map_add,lattice_quotient_zero,add_zero]

end ANNS.ComplexTorus
