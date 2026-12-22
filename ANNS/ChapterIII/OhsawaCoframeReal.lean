module

public import ANNS.ChapterIII.OhsawaGramContraction

/-! # ANNS III.2.193(i). Realifying a unitary coframe and pairing real second derivatives. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2750000
set_option synthInstance.maxHeartbeats 220000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
namespace ANNS.ChapterIII.Ohsawa.Hartogs

open ComplexTangent ComplexGeometry Filter Set Bundle Bornology Manifold
open QConvexity.RealModel OneOne
open Fundamental.Metric
open scoped ContDiff Manifold Topology Bundle InnerProductSpace ComplexOrder ComplexConjugate
set_option synthInstance.maxHeartbeats 430000
set_option synthInstance.maxSize 65536
set_option maxRecDepth 4800
set_option backward.defeqAttrib.useBackward true
variable {n : ℕ} {X : Type} [TopologicalSpace X] {A : Atlas X} {b : A.Pure n}
local notation "T" => 𝓘(ℝ,R n)
open scoped Matrix
open Bidegree.FiberHodge Plurisubharmonic Plurisubharmonic.Chain Jet
open ANNS.GreeneWu ANNS.GreeneWu.Beltrami
variable {G M : OneOne.Mat n}

variable (d : Coframe G M)

def column (i : Fin n) : H n := d.B *ᵥ OneOne.e i

def realColumn (l : Fin (2*n)) : R n :=
  let k : Fin 2 × Fin n := finProdFinEquiv.symm l
  E n (if k.1 = 0 then column d k.2 else Complex.I • column d k.2)

theorem even_column (i : Fin n) :
    realColumn d (finProdFinEquiv ((0:Fin 2),i)) = E n (column d i) := by
  simp [realColumn]

theorem odd_column (i : Fin n) :
    realColumn d (finProdFinEquiv ((1:Fin 2),i)) =
      E n (Complex.I • column d i) := by
  simp [realColumn]

theorem pair_column (i j : Fin n) :
    OneOne.h G (column d i) (column d j) = if i = j then 1 else 0 := by
  rw [column,column,← h_pull,d.unit,h_e,Matrix.one_apply]

theorem evaluate_column (i : Fin n) :
    OneOne.h M (column d i) (column d i) = (d.γ i : ℂ) := by
  rw [column,← h_pull,d.spectrum,h_e,Bidegree.FiberHodge.diag,Matrix.diagonal_apply_eq]

theorem real_column_inner (k l : Fin (2*n)) :
    OneOne.g G ((E n).symm (realColumn d k)) ((E n).symm (realColumn d l)) =
      if k = l then 2 else 0 := by
  obtain ⟨⟨i,u⟩,rfl⟩ := (finProdFinEquiv (m:=2) (n:=n)).surjective k
  obtain ⟨⟨j,v⟩,rfl⟩ := (finProdFinEquiv (m:=2) (n:=n)).surjective l
  simp only [g_eq,Equiv.apply_eq_iff_eq,Prod.mk.injEq]
  fin_cases i <;> fin_cases j <;> by_cases e : u = v <;>
    simp [even_column,odd_column,h_left,h_right,pair_column,e]

theorem paired_value {f : R n → ℝ} {z : H n}
    (s : ContDiffAt ℝ 2 f (E n z)) (m : M = Strict.matrix (f ∘ E n) z) (i : Fin n) :
    sndD f (E n z) (E n (column d i)) (E n (column d i)) +
    sndD f (E n z) (E n (Complex.I • column d i)) (E n (Complex.I • column d i)) =
      4 * d.γ i := by
  subst M
  have v := evaluate_column d i
  rw [h_quad (s.comp (f:=⇑(E n)) z (E n).contDiff.contDiffAt),Complex.ofReal_inj,
    quad_real,rotate_second s,rotate_second s] at v
  linarith

end ANNS.ChapterIII.Ohsawa.Hartogs

