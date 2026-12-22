module

public import ANNS.ChapterIII.ManifoldOrientation
public import ANNS.ChapterIII.SmoothComparison

/-! # ANNS III.2.96. Interleaving the real and imaginary coordinates in the order of the complex orientation. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
namespace ANNS.ChapterIII.ComplexGeometry

open AlgebraicGeometry ANNS.ChapterII ANNS.ChapterII.Ringed ComplexTangent Filter Set
open scoped Topology Manifold ContDiff Classical

variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    {n m k : ℕ}

namespace Atlas.Paired

open Complex MeasureTheory
open ANNS.OrientedAtlasIntegral

variable {A : Atlas X} {B : Atlas Y} {F : X → Y} {p q : ℕ}

abbrev Model (p : ℕ) := Fin (p * 2) → ℝ

def index (i : Fin p) (j : Fin 2) : Fin (p * 2) := finProdFinEquiv (i,j)

theorem index_val (i : Fin p) (j : Fin 2) : (index i j).val = 2 * i.val + j.val := by
  simp [index,finProdFinEquiv,mul_comm,add_comm]

def complexify (p : ℕ) : Model p ≃ₗ[ℝ] H p where
  toFun x i := (x (index i 0) : ℂ) + (x (index i 1) : ℂ) * I
  invFun z k := ![(z (finProdFinEquiv.symm k).1).re,(z (finProdFinEquiv.symm k).1).im]
    (finProdFinEquiv.symm k).2
  left_inv x := by
    funext k
    obtain ⟨⟨i,j⟩,rfl⟩ := finProdFinEquiv.surjective k
    fin_cases j <;> simp [index]
  right_inv z := by
    funext i
    simp [index]
  map_add' x y := by
    funext i
    simp only [Pi.add_apply,ofReal_add]
    ring
  map_smul' a x := by
    funext i
    simp only [Pi.smul_apply,smul_eq_mul,ofReal_mul,RingHom.id_apply,real_smul]
    ring

def join (p : ℕ) : Model p ≃L[ℝ] H p := (complexify p).toContinuousLinearEquiv

theorem join_apply (y : Model p) (i : Fin p) :
    join p y i = (y (index i 0) : ℂ) + (y (index i 1) : ℂ) * I := rfl

theorem join_real (i : Fin p) : join p (Pi.single (index i 0) 1) = OneOne.e i := by
  funext j
  simp [join_apply,index,OneOne.e,Pi.single_apply]
  split <;> simp

theorem join_imag (i : Fin p) : join p (Pi.single (index i 1) 1) = I • OneOne.e i := by
  funext j
  simp [join_apply,index,OneOne.e,Pi.single_apply]
  split <;> simp

end Atlas.Paired

end ANNS.ChapterIII.ComplexGeometry
