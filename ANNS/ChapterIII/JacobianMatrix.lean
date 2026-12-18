module

public import ANNS.ChapterIII.JacobianRows
public import ANNS.ChapterIII.HolomorphicJacobian
public import Oka.AnalyticRankLocus
public import ANNS.ChapterIII.ReductionRegularSet

/-! # ANNS III.2.52. Matching the matrix in (163) with the derivatives of §1 -/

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
open Coherence ANNS.ChapterII.SheafModules

variable {R T : LocRingSpC} {x : R.space} {U V W : Opens R.space} {n m k : ℕ}

namespace AnalyticGeometry

open QuotientCoherence (germAt germAt_res)

variable {A B : Set R.space} {D : Opens (H n)}

open LocalCoordinates

namespace Jacobian

open IsLocalRing Dimension
open scoped ENat

variable {p : D} {S : Set D} {W : Opens D} {r d : ℕ}

open Module

variable (s : Fin m → Sections (model D).space W)

def matrix (s : Fin m → Sections (model D).space W) (p : D) :=
  ANNS.ChapterIII.Jacobian.hol (tuple s) p.val

theorem entry (hp : p ∈ W) (i : Fin m) (j : Fin n) :
    matrix s p i j = Polydisc.coordD j (Euclidean.extend W (s i)) p.val :=
  ANNS.ChapterIII.Jacobian.hol_coord (analytic_tuple s hp).differentiableAt i j

theorem rank_add_nullity (hp : p ∈ W) :
    (matrix s p).rank + nullity p (germs s hp) = n := by
  rw [matrix,ANNS.ChapterIII.Jacobian.hol,Matrix.rank_eq_finrank_range_toLin _
    (Pi.basisFun ℂ (Fin m)) (Pi.basisFun ℂ (Fin n)),Matrix.toLin_eq_toLin',
    Matrix.toLin'_toMatrix',← rows_eq s hp]
  exact ranks p _

def partials (s : Fin m → Sections (model D).space W) :
    Matrix (Fin m) (Fin n) (Sections (model D).space W) :=
  Matrix.of fun i j ↦ (Atlas.domain D).ofGood W
    (fun p ↦ Polydisc.coordD j (Euclidean.extend W (s i)) p.val)
    (fun _ hp ↦ (Atlas.domain_iff (u := Polydisc.coordD j (Euclidean.extend W (s i)))
      (fun _ ↦ rfl)).mpr (Polydisc.coordD_analytic (Euclidean.analytic hp (s i)) j))

theorem values (y : W) :
    (partials s).map ((model D).value y) = matrix s y.val := by
  ext i j
  rw [entry s y.property]
  exact Atlas.value (A := Atlas.domain D) (W := W) (partials s i j) y

end Jacobian

end AnalyticGeometry

end ANNS.ChapterIII.ComplexGeometry
