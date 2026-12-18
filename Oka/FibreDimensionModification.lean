module

public import Oka.FibreDimensionDenseSingle
public import Oka.NormalizeModificationLocus

/-! Local dimension strata, equidimensionality and irreducibility of proper modifications. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.AnalyticSpace.FibreDimension
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf AnalyticSpace StalkRing RegularSequence AnalyticDimension AnalyticSets
variable {X Y Z : AnalyticSpace} {I J : Type} [Fintype I] [Fintype J]
variable {W : AnalyticSpace} {x : X} {y : Y} {z : Z} {w : W}
variable {k n d m : ℕ} {P Q : ClosedIdeal X} {f : X ⟶ Y}
variable {E F L : Set X} {D : Set Y} {q : ℕ}

open Normalize

variable (u : IsModification f.hol)
include u

theorem main_dense : closure (univ ∩ f.base ⁻¹' (isoOpen f.hol : Set Y)) = univ := by
  rw [univ_inter,u.dense_preimage_iso.closure_eq]

omit u in
theorem main_single (y : Y) (hy : y ∈ isoOpen f.hol) :
    (univ ∩ Fiber f.base y).Subsingleton :=
  fun _ ha _ hb => IsoNear.single (u := f.hol) hy ha.2 hb.2

theorem mod_max (y : Y) :
    IsGreatest (localDim X.A univ '' Fiber f.base y) (localDim Y.A univ y) := by
  have e : f.base '' univ = univ := Set.image_univ.trans (Set.range_eq_univ.mpr u.onto)
  have t := dense_max (analytic_univ X.A) (proper_univ u.proper) (main_dense u)
    (fun z hz => (main_single (f := f) z hz).finite) (show y ∈ f.base '' univ by rw [e]; trivial)
  rwa [e,univ_inter] at t

theorem mod_strata (d : WithBot ℕ∞) :
    locus Y.A univ d = f.base '' locus X.A univ d := by
  have l := dense_strata (analytic_univ X.A) (proper_univ u.proper) (main_dense u)
    (fun z hz => (main_single (f := f) z hz).finite) d
  rwa [Set.image_univ,Set.range_eq_univ.mpr u.onto] at l

theorem mod_bounded (n : ℕ) : Bounded Y.A univ n ↔ Bounded X.A univ n := by
  have t := dense_bound (analytic_univ X.A) (proper_univ u.proper) (main_dense u)
    (fun z hz => (main_single (f := f) z hz).finite) n
  rwa [Set.image_univ,Set.range_eq_univ.mpr u.onto] at t

theorem mod_pure (n : ℕ) : PureDim Y.A univ n ↔ PureDim X.A univ n := by
  have t := dense_pure_iff (analytic_univ X.A) (proper_univ u.proper) (main_dense u)
    (main_single (f := f)) n
  rwa [Set.image_univ,Set.range_eq_univ.mpr u.onto] at t

theorem mod_irreducible : Irreducible Y.A univ ↔ Irreducible X.A univ := by
  have t := dense_irreducible (analytic_univ X.A) (proper_univ u.proper)
    (main_dense u) (main_single (f := f))
  rwa [Set.image_univ,Set.range_eq_univ.mpr u.onto] at t
end Oka.Grauert.AnalyticSpace.FibreDimension
