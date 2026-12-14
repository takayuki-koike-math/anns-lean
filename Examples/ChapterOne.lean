import ANNS.ChapterI.RootContinuity
import ANNS.ChapterI.LiouvilleNumbers
import ANNS.ChapterI.HermitianMatrices
import ANNS.ChapterI.LorentzHermitian
import ANNS.ChapterI.MatrixContinuity
import ANNS.ChapterI.HermitianSignature
import ANNS.ChapterI.OrderedEigenvalues

/-! Downstream uses of the Chapter I interfaces. -/

open ANNS.ChapterI ANNS.RootContinuity
open Filter Topology
open scoped ComplexOrder

-- No choice of an ordering of the roots is needed, even through a collision.
example (a : ℝ → Fin 2 → ℂ) (ha : ∀ i, Continuous (fun t => a t i)) :
    Continuous (fun t => unorderedRoots (a t)) := lemma_1_3 a ha

-- Recover the root multiset, so multiplicities are part of the interface.
example (a : Fin 3 → ℂ) :
    rootsMultiset (unorderedRoots a) = (coefficientPolynomial a).val.roots :=
  rootsMultiset_unorderedRoots a

-- Every Liouville real supplies an irrational example outside the Diophantine set.
example {x : ℝ} (hx : Liouville x) : Irrational x ∧ ¬ Diophantine x :=
  ⟨hx.irrational, not_diophantine_of_liouville hx⟩

-- Recover the literal trailing-block form in ANNS, with zero-based Fin indices.
example {n ℓ : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (hA : A.PosSemidef)
    (hd : ∀ j : Fin n, ℓ ≤ j.val → A j j = 0) (i j : Fin n)
    (hij : ℓ ≤ max i.val j.val) : A i j = 0 := by
  apply mini_exercise_2_1 hA {k | ℓ ≤ k.val} hd i j
  exact le_max_iff.mp hij

example (H : Matrix (Fin 3) (Fin 3) ℂ) (hH : H.PosDef) :
    ∃! A : Matrix (Fin 3) (Fin 3) ℂ, A.PosDef ∧ A^2 = H := mini_exercise_2_2 hH

-- The normal form remains a useful special case.
example {A D : ℂ × EuclideanSpace ℂ (Fin 2)}
    (hA : 0 < (lorentzForm A A).re) (hAD : lorentzForm A D = 0) :
    (lorentzForm D D).re ≤ 0 ∧ (lorentzForm D D = 0 ↔ D = 0) :=
  lemma_2_4_normal_form hA hAD

-- The full I.2.4 entry point needs only the eigenvalue-count signature in a chosen basis.
example {ι V : Type*} [Fintype ι] [DecidableEq ι] [AddCommGroup V] [Module ℂ V]
    (b : Module.Basis ι ℂ V) (h : ANNS.HermitianSignature.Form V)
    (hh : ∀ v w, star (h v w) = h w v)
    (hs : ANNS.HermitianSignature.HasLorentzSignature
      (ANNS.HermitianSignature.formMatrix_isHermitian b h hh))
    (A D : V) (hA : 0 < h A A) (hAD : h A D = 0) :
    h D D ≤ 0 ∧ (h D D = 0 ↔ D = 0) := lemma_2_4 b h hh hs A D hA hAD

example (A B : ℝ → Matrix (Fin 2) (Fin 2) ℂ) (hA : Continuous A) (hB : Continuous B)
    (hAH : ∀ t, (A t).IsHermitian) (hBH : ∀ t, (B t).IsHermitian)
    (h₀ : (A 0 - B 0).PosDef) :
    ∀ᶠ t in nhds 0, (A t - B t).PosDef :=
  mini_exercise_3_3_ii A B hA hB hAH hBH h₀

-- The eigenvalue labels stay continuous even at repeated eigenvalues, with varying weights.
example (H W : ℝ → Matrix (Fin 2) (Fin 2) ℂ) (hH : Continuous H) (hW : Continuous W)
    (hh : ∀ t, (H t).IsHermitian) (hp : ∀ t, (W t).PosDef)
    (i : Fin (Fintype.card (Fin 2))) :
    Continuous (fun t => ANNS.OrderedEigenvalues.relativeEigenvalues (hh t) (hp t) i) :=
  exercise_2 H W hH hW hh hp i
