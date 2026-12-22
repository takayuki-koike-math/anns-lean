module

public import ANNS.ChapterIII.CupSingularCells
public import ANNS.ChapterIII.CupTopNumber

/-! # ANNS III.2, (202)–(203). An integral singular cup product, with the ordinary comparison. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1700000
set_option synthInstance.maxHeartbeats 250000
set_option maxRecDepth 5800
set_option backward.defeqAttrib.useBackward true

open CategoryTheory Set Function Filter MeasureTheory TopologicalSpace
open scoped ContDiff Classical Topology Simplicial TensorProduct
open ANNS ANNS.SimplexCurrents ANNS.SimplexFormStokes
open ANNS.ChapterIII.ComplexTangent
open ANNS.ChapterIII.Bidegree ANNS.ChapterIII.Bidegree.WithFrame
namespace ANNS.ChapterIII.IntersectionCup

variable {n m p q r : ℕ} {Ω : Opens (H n)}

open ComplexGeometry ComplexGeometry.HolBundle ComplexGeometry.HolBundle.Presentation
open Bidegree.WithFrame.Connection Bundle
open ComplexGeometry.ChernProduct
open Dolbeault.ScalarForms Dolbeault.ScalarForms.Smooth.Flatness
open CurrentDR CurrentDR.Pairing
open ANNS.Integral.SimplicialCochains
open scoped Bundle Manifold
variable {M : TopCat.{0}} {A : Atlas M}
    {V : M → Type} [∀ x, AddCommGroup (V x)] [∀ x, Module ℂ (V x)]
    [TopologicalSpace (TotalSpace (H 1) V)] {P : Presentation A V 1}
    {U W : Opens M} {s : ModelSpace p → M}

variable {Y : SSet.{0}}

open ANNS.ChapterII ANNS.ChapterII.Ringed
open OrderedCech OrderedCech.Comparison OrderedCech.TopologicalComparison
open Matrix
attribute [local instance] OrderedCech.has_ext

open ExponentialSequence AnalyticGeometry

variable {K : Type} {f : K → Factor A}

open HodgeVolume

variable {T : Type} [Fintype T]

open ANNS.SmallSingular (singular)
variable {I : Type} {B : I → Opens M} {l : Y _⦋0⦌ → I}

namespace FaceMap

variable {X : SSet.{0}} (u : FaceMap Y X)

theorem pull_product (v : K → Cohomology X ℤ 2) (ks : List K) :
    u.pull ℤ _ (cupProduct v ks) =
      cupProduct (fun k => u.pull ℤ 2 (v k)) ks := by
  induction ks with
  | nil => rfl
  | cons k ks ih =>
    change u.pull ℤ _ (cup (Nat.add_comm 2 (2*ks.length)) (v k) (cupProduct v ks)) = _
    rw [u.pull_cup,ih]
    rfl

theorem pull_inDegree (v : K → Cohomology X ℤ 2) (ks : List K)
    (e : 2*ks.length = p) :
    u.pull ℤ p (cupInDegree v ks e) =
      cupInDegree (fun k => u.pull ℤ 2 (v k)) ks e := by
  subst p
  exact u.pull_product v ks

theorem pull_topCup (v : Fin n → Cohomology X ℤ 2) :
    u.pull ℤ (2*n) (topCup v) = topCup (fun i => u.pull ℤ 2 (v i)) :=
  u.pull_inDegree v _ _

end FaceMap

abbrev Ordinary (M : TopCat.{0}) (p : ℕ) := ANNS.AlgebraicTopology.SingularCohomology M ℤ p

def singIso (M : TopCat.{0}) (p : ℕ) :=
  ordinaryCohomologyEquiv (singular M) ℤ p

def ordinaryProduct (v : Fin n → Ordinary M 2) : Ordinary M (2*n) :=
  singIso M (2*n) (topCup (fun i => (singIso M 2).symm (v i)))

namespace OrientedCells
variable (R : OrientedCells A p Y T)

def fundamentalValue : Ordinary M p →ₗ[ℤ] ℤ :=
  (evaluate ℤ R.singularChain R.singularClosed).comp (singIso M p).symm.toLinearMap

theorem fundamentalValue_product (R : OrientedCells A (2*n) Y T) (v : Fin n → Ordinary M 2) :
    R.fundamentalValue (ordinaryProduct v) =
      R.degree (topCup (fun i => (R.D.ordinary R.charted).pull ℤ 2
        ((singIso M 2).symm (v i)))) := by
  rw [fundamentalValue,ordinaryProduct,LinearMap.comp_apply,LinearEquiv.coe_coe,
    LinearEquiv.symm_apply_apply,R.evaluate_pull,FaceMap.pull_topCup]

end OrientedCells


end ANNS.ChapterIII.IntersectionCup
