module

public import ANNS.ChapterIII.LocalAnticommute

/-! # ANNS III.2.19. Matrix products of smooth differential forms. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 240000

namespace ANNS.ChapterIII.Bidegree.WithFrame

open Complex ComplexTangent TopologicalSpace Filter Set
open scoped ComplexConjugate Classical ContDiff Topology TensorProduct
open TensorProduct OneOne Jacobian Wirtinger Levi

variable {n m p q r s : ℕ} {U : Opens (H n)} {V : Opens (H m)} {x : H n} {F : H n → H m}

namespace Connection

open Matrix

variable {k l : ℕ}

abbrev Table (U : Opens (H n)) (r s : ℕ) := Matrix (Fin r) (Fin s) (Local U)
abbrev Square (U : Opens (H n)) (r : ℕ) := Table U r r
abbrev Functions (U : Opens (H n)) (r s : ℕ) := Matrix (Fin r) (Fin s) (Scalar U)

def Typed (p q : ℕ) (L : Table U r s) : Prop := ∀ i j, L i j ∈ degree U p q

def TypedColumn (p q : ℕ) (u : Column U r) : Prop := ∀ i, u i ∈ degree U p q

def IsOne (L : Table U r s) : Prop := ∀ i j, OneForm (L i j)

theorem Typed.mul {L : Table U r s} {M : Table U s k} (hl : Typed p q L) (hm : Typed m l M) :
    Typed (p+m) (q+l) (L*M) := by
  intro i j
  rw [Matrix.mul_apply]
  exact Submodule.sum_mem _ fun a _ ↦ wedge_degree (hl i a) (hm a j)

theorem Typed.apply {L : Table U r s} {v : Column U s} (hl : Typed p q L)
    (hv : TypedColumn m l v) : TypedColumn (p+m) (q+l) (L *ᵥ v) := by
  intro i
  change (∑ j, L i j * v j) ∈ _
  exact Submodule.sum_mem _ fun a _ ↦ wedge_degree (hl i a) (hv a)

theorem Typed.add {L M : Table U r s} (hl : Typed p q L) (hm : Typed p q M) :
    Typed p q (L+M) :=
  fun i j ↦ Submodule.add_mem _ (hl i j) (hm i j)

theorem Typed.one {L : Table U r s} (hl : Typed 1 0 L) : IsOne L :=
  fun i j ↦ hol_one (hl i j)

def includeM (U : Opens (H n)) (r : ℕ) :
    Matrix (Fin r) (Fin r) (Scalar U) →+* Square U r :=
  (scalar U).toRingHom.mapMatrix

theorem includeM_apply (L : Functions U r r) (i j : Fin r) :
    includeM U r L i j = scalar U (L i j) := rfl

theorem includeM_degree (L : Functions U r r) : Typed 0 0 (includeM U r L) :=
  fun _ _ ↦ scalar_degree _

def opMatrix (t : Side) (L : Table U r s) : Table U r s := L.map (onForms U t)

def diff (L : Table U r s) : Table U r s := L.map (d (direction U))

theorem diff_eq (L : Table U r s) : diff L = opMatrix .hol L + opMatrix .anti L := rfl

theorem Typed.op_hol {L : Table U r s} (hl : Typed p q L) :
    Typed (p+1) q (opMatrix .hol L) :=
  fun i j ↦ hol_shift _ (hl i j)

theorem Typed.op_anti {L : Table U r s} (hl : Typed p q L) :
    Typed p (q+1) (opMatrix .anti L) :=
  fun i j ↦ anti_shift _ (hl i j)

theorem Typed.diff_one {L : Table U r s} (hl : Typed 0 0 L) : IsOne (diff L) :=
  fun i j ↦ d_one (hl i j)

end Connection

end ANNS.ChapterIII.Bidegree.WithFrame
