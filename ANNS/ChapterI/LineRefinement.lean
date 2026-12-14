module

public import ANNS.ChapterI.LineClassification
public import ANNS.ChapterI.IntegralCechSimplicialCoefficients

/-! # Refining both axes in the Čech–singular comparison
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1200000
open Set Function Topology Filter
open scoped Classical

namespace ANNS.LineClass

open CategoryTheory Integral Integral.CechSimplicial ANNS.SmallSingular
open scoped Simplicial
universe u
variable {X κ ι : Type u} [TopologicalSpace X] {W : κ → Set X} {U : ι → Set X}
structure Refine (W : κ → Set X) (U : ι → Set X) where
  f : κ → ι
  le : ∀ i,W i ⊆ U (f i)

abbrev sub (U : ι → Set X) := ANNS.SmallSingular.inSubset X ∘ U
abbrev bic (U : ι → Set X) := signedDiagram (sub U) ℤ

namespace Refine

variable (r : Refine W U)

def simplex {q : ℕ} (t : Fin (q+1) → κ) :
    (intersection (sub W) t : SSet) ⟶ (intersection (sub U) (r.f ∘ t) : SSet) :=
  SSet.Subcomplex.homOfLE (le_iInf fun i ↦
    (iInf_le (fun j ↦ ANNS.SmallSingular.inSubset X (W (t j))) i).trans
      (inSubset_mono X (r.le (t i))))

def comp (p q : ℕ) : Cochain (sub U) ℤ p q →ₗ[ℤ] Cochain (sub W) ℤ p q where
  toFun c t := Integral.SimplicialCochains.pullback ℤ (r.simplex t) p (c (r.f ∘ t))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem horizontal (p q : ℕ) (c : Cochain (sub U) ℤ p q) :
    r.comp p (q+1) (coboundary (sub U) ℤ p q c) = coboundary (sub W) ℤ p q (r.comp p q c) := by
  funext t
  change Integral.SimplicialCochains.pullback ℤ _ p (coboundary (sub U) ℤ p q c (r.f ∘ t)) = _
  rw [coboundary_apply,coboundary_apply,map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_zsmul]
  rfl

theorem vertical (p q : ℕ) (c : Cochain (sub U) ℤ p q) :
    r.comp (p+1) q (differential (sub U) ℤ p q c) =
      differential (sub W) ℤ p q (r.comp p q c) := by
  funext t
  exact Integral.SimplicialCochains.pullback_differential ℤ (r.simplex t) p _

def hom : Integral.FirstQuadrant.Hom (bic U) (bic W) where
  component p q := r.comp q p
  horizontal p q := r.horizontal q p
  vertical p q c := by
    change r.comp (q+1) p ((-1 : ℤ)^p • differential (sub U) ℤ q p c) =
      (-1 : ℤ)^p • differential (sub W) ℤ q p (r.comp q p c)
    rw [map_smul,r.vertical]

end Refine

def toTotal (U : ι → Set X) (q : ℕ) (a : AlgebraicTopology.SingularCohomology X ℤ q) :=
  unionTotalEquiv (sub U) ℤ q (Integral.SmallSingular.ordinaryRestriction X U ℤ q a)

theorem toTotal_injective (hop : ∀ i,IsOpen (W i)) (hc : ∀ x,∃ i,x ∈ W i) :
    Injective (toTotal W 2) :=
  (unionTotalEquiv (sub W) ℤ 2).injective.comp
    (Integral.SmallSingular.ordinaryRestriction_bijective X W hop hc ℤ 2).1

theorem Refine.union_edge (r : Refine W U) (q : ℕ)
    (x : Integral.SimplicialCochains.Cohomology (union (sub U) : SSet) ℤ q) :
    r.hom.transpose.edgeMap q (unionGradedCohomologyEquiv (sub U) ℤ q x) =
      unionGradedCohomologyEquiv (sub W) ℤ q (Integral.SimplicialCochains.cohomologyPullback ℤ
        (refinementMap X W U r.f r.le) q x) := by
  refine Quotient.inductionOn x ?_
  intro a
  apply congrArg ((bic W).transpose.edge.classOf (bic W).transpose.d_square q)
  apply Subtype.ext
  change r.hom.transpose.ambient (unionGradedEquiv (sub U) ℤ q a.val).val =
    (unionGradedEquiv (sub W) ℤ q (Integral.SimplicialCochains.pullback ℤ
      (refinementMap X W U r.f r.le) q a.val)).val
  rw [unionGradedEquiv_apply,unionGradedEquiv_apply,Integral.FirstQuadrant.Hom.ambient_single]
  rfl

theorem Refine.restrict (r : Refine W U) (q : ℕ)
    (x : AlgebraicTopology.SingularCohomology X ℤ q) :
    Integral.SimplicialCochains.cohomologyPullback ℤ (refinementMap X W U r.f r.le) q
      (Integral.SmallSingular.ordinaryRestriction X U ℤ q x) =
    Integral.SmallSingular.ordinaryRestriction X W ℤ q x := by
  unfold Integral.SmallSingular.ordinaryRestriction
  simp only [LinearMap.comp_apply]
  generalize (Integral.SimplicialCochains.ordinaryCohomologyEquiv (singular X) ℤ q).symm x = y
  refine Quotient.inductionOn y ?_
  intro a
  rfl

theorem Refine.total (r : Refine W U) (q : ℕ)
    (x : AlgebraicTopology.SingularCohomology X ℤ q) :
    r.hom.totalMap q (toTotal U q x) = toTotal W q x := by
  change r.hom.totalMap q ((bic U).oppositeEdgeComparison q
    (unionGradedCohomologyEquiv (sub U) ℤ q (Integral.SmallSingular.ordinaryRestriction X U ℤ q x))) = _
  rw [Integral.FirstQuadrant.Hom.opposite_inclusion_natural,r.union_edge,r.restrict]
  rfl

end ANNS.LineClass
