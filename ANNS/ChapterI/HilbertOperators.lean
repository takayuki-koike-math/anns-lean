module

public import ANNS.ChapterI.HilbertSubquotients
public import Mathlib.RingTheory.Noetherian.Basic
public import Mathlib.Algebra.Algebra.Subalgebra.Lattice

/-! # Noetherian families of commuting operators

The Hilbert--Serre induction removes one homogeneous generator at a time.
Invariant subspaces let us do this without choosing a new polynomial-ring
module instance for each kernel and quotient.
-/

@[expose] public noncomputable section

namespace ANNS.Hilbert

variable {K M ι : Type*} [Field K] [AddCommGroup M] [Module K M]

/-- Subspaces preserved by every operator in a family. -/
abbrev InvariantSubmodule (T : ι → Module.End K M) :=
  {p : Submodule K M // ∀ i, ∀ x ∈ p, T i x ∈ p}

/-- Restrict a family of operators to a common invariant subspace. -/
def restrictOperators (T : ι → Module.End K M) (N : Submodule K M)
    (hN : ∀ i, ∀ x ∈ N, T i x ∈ N) (i : ι) : Module.End K N where
  toFun x := ⟨T i x, hN i x x.property⟩
  map_add' x y := Subtype.ext (map_add (T i) x.val y.val)
  map_smul' r x := Subtype.ext (map_smul (T i) r x.val)

/-- Descend a family of operators to a common invariant quotient. -/
def quotientOperators (T : ι → Module.End K M) (N : Submodule K M)
    (hN : ∀ i, ∀ x ∈ N, T i x ∈ N) (i : ι) : Module.End K (M ⧸ N) :=
  N.mapQ N (T i) (hN i)

@[simp] theorem quotientOperators_mk (T : ι → Module.End K M) (N : Submodule K M)
    (hN : ∀ i, ∀ x ∈ N, T i x ∈ N) (i : ι) (x : M) :
    quotientOperators T N hN i (N.mkQ x) = N.mkQ (T i x) := rfl

/-- Invariant subspaces of a submodule embed into the original invariant lattice. -/
def invariantSubmoduleEmbedding (T : ι → Module.End K M) (N : Submodule K M)
    (hN : ∀ i, ∀ x ∈ N, T i x ∈ N) :
    InvariantSubmodule (restrictOperators T N hN) ↪o InvariantSubmodule T :=
  OrderEmbedding.ofMapLEIff
    (fun p => ⟨p.val.map N.subtype, by
      rintro i x ⟨y, hy, rfl⟩
      exact ⟨restrictOperators T N hN i y, p.property i y hy, rfl⟩⟩)
    (by
      intro p q
      change p.val.map N.subtype ≤ q.val.map N.subtype ↔ p.val ≤ q.val
      exact Submodule.map_le_map_iff_of_injective (Submodule.injective_subtype N) _ _)

/-- Invariant subspaces of a quotient embed by inverse image. -/
def invariantQuotientEmbedding (T : ι → Module.End K M) (N : Submodule K M)
    (hN : ∀ i, ∀ x ∈ N, T i x ∈ N) :
    InvariantSubmodule (quotientOperators T N hN) ↪o InvariantSubmodule T :=
  OrderEmbedding.ofMapLEIff
    (fun p => ⟨p.val.comap N.mkQ, by
      intro i x hx
      exact p.property i (N.mkQ x) hx⟩)
    (by
      intro p q
      change p.val.comap N.mkQ ≤ q.val.comap N.mkQ ↔ p.val ≤ q.val
      exact Submodule.comap_le_comap_iff_of_surjective N.mkQ_surjective)

/-- Noetherianity passes to invariant submodules. -/
theorem invariant_noetherian_submodule (T : ι → Module.End K M)
    (h : WellFoundedGT (InvariantSubmodule T)) (N : Submodule K M)
    (hN : ∀ i, ∀ x ∈ N, T i x ∈ N) :
    WellFoundedGT (InvariantSubmodule (restrictOperators T N hN)) := by
  let := h
  exact (invariantSubmoduleEmbedding T N hN).dual.wellFoundedLT

/-- Noetherianity passes to invariant quotients. -/
theorem invariant_noetherian_quotient (T : ι → Module.End K M)
    (h : WellFoundedGT (InvariantSubmodule T)) (N : Submodule K M)
    (hN : ∀ i, ∀ x ∈ N, T i x ∈ N) :
    WellFoundedGT (InvariantSubmodule (quotientOperators T N hN)) := by
  let := h
  exact (invariantQuotientEmbedding T N hN).dual.wellFoundedLT

/-- A zero operator imposes no invariance condition and may be deleted. -/
theorem invariant_noetherian_tail {m : ℕ} (T : Fin (m + 1) → Module.End K M)
    (h : WellFoundedGT (InvariantSubmodule T)) (hzero : T 0 = 0) :
    WellFoundedGT (InvariantSubmodule (fun i : Fin m => T i.succ)) := by
  let := h
  let e : InvariantSubmodule (fun i : Fin m => T i.succ) ↪o InvariantSubmodule T :=
    OrderEmbedding.ofMapLEIff (fun p => ⟨p.val, by
      intro i
      refine Fin.cases ?_ (fun j => p.property j) i
      intro x hx
      simp [hzero]⟩) (fun _ _ => Iff.rfl)
  exact e.dual.wellFoundedLT

/-- With no operators, the ascending-chain condition is finite-dimensionality. -/
theorem invariant_finite_empty (T : Fin 0 → Module.End K M)
    (h : WellFoundedGT (InvariantSubmodule T)) : Module.Finite K M := by
  let := h
  let e : Submodule K M ↪o InvariantSubmodule T :=
    OrderEmbedding.ofMapLEIff (fun p => ⟨p, fun i => Fin.elim0 i⟩) (fun _ _ => Iff.rfl)
  let : IsNoetherian K M := isNoetherian_mk e.dual.wellFoundedLT
  infer_instance

section AlgebraAction

variable {A : Type*} [CommRing A] [Algebra K A] [Module A M] [IsScalarTower K A M]

/-- Multiplication by a family of algebra elements as linear operators. -/
def scalarOperators (x : ι → A) (i : ι) : Module.End K M :=
  (LinearMap.lsmul A M (x i)).restrictScalars K

/-- If elements generate the algebra, invariant vector subspaces are submodules. -/
def invariantAlgebraEmbedding (x : ι → A)
    (hgen : Algebra.adjoin K (Set.range x) = ⊤) :
    InvariantSubmodule (scalarOperators (K := K) (M := M) x) ↪o Submodule A M :=
  OrderEmbedding.ofMapLEIff (fun p =>
    { carrier := p.val
      zero_mem' := p.val.zero_mem
      add_mem' := p.val.add_mem
      smul_mem' := by
        intro a y hy
        have ha : a ∈ Algebra.adjoin K (Set.range x) := hgen ▸ Algebra.mem_top
        induction ha using Algebra.adjoin_induction generalizing y with
        | mem a ha =>
          obtain ⟨i, rfl⟩ := ha
          exact p.property i y hy
        | algebraMap r =>
          change (algebraMap K A r) • y ∈ p.val
          rw [algebraMap_smul]
          exact p.val.smul_mem r hy
        | add a b ha hb ia ib =>
          change (a + b) • y ∈ p.val
          rw [add_smul]
          exact p.val.add_mem (ia hy) (ib hy)
        | mul a b ha hb ia ib =>
          change (a * b) • y ∈ p.val
          rw [mul_smul]
          exact ia (ib hy) }) (fun _ _ => Iff.rfl)

/-- The operator version of the ascending-chain condition follows from the
ordinary Noetherian-module hypothesis. -/
theorem invariant_noetherian_of_generators [IsNoetherian A M] (x : ι → A)
    (hgen : Algebra.adjoin K (Set.range x) = ⊤) :
    WellFoundedGT (InvariantSubmodule (scalarOperators (K := K) (M := M) x)) :=
  (invariantAlgebraEmbedding x hgen).dual.wellFoundedLT

end AlgebraAction

end ANNS.Hilbert
