module

public import ANNS.ChapterIII.JacobianMatrix
public import ANNS.ChapterIII.AnalyticGermTest
public import ANNS.ChapterIII.ReducedFunctionSheaf

/-! # ANNS III.2.52. The vanishing of minors as a germ of an analytic subset -/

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

open Oka.Grauert (EquationsAt)

theorem of_equations (h : IsComplexSpace R) (hr : Reduced R)
    (ha : EquationsAt (ReducedFunctions.functions h hr) A x) :
    Branches.Analytic R x (setGerm R x A) := by
  obtain ⟨V,hx,I,fi,g,hg⟩ := ha
  let e := Fintype.equivFin I
  refine Branches.equations_iff.mpr ⟨V,hx,_,g ∘ e.symm,fun y ↦ (hg y).trans ?_⟩
  exact e.symm.surjective.forall (p := fun i ↦ R.value y (g i) = 0)

theorem rank_lt (hp : p ∈ W) (k : ℕ) :
    Branches.Analytic (model D) p (setGerm (model D) p {q | (matrix s q).rank < k}) := by
  let h := example_2_3_domain D
  let ha := example_2_31_i h
  let hr := Components.manifold_reduced h
  apply of_equations ha hr
  let B := ReducedFunctions.functions ha hr
  let M : Matrix (Fin m) (Fin n) (Oka.Transfer.Coeff B.R W) := partials s
  refine Oka.Grauert.LocalRank.analytic_rank_lt (B := B) p M hp k fun y ↦ ?_
  exact iff_of_eq (congrArg (fun a : Matrix (Fin m) (Fin n) ℂ ↦ a.rank < k)
    (values s y).symm)

end Jacobian

end AnalyticGeometry

end ANNS.ChapterIII.ComplexGeometry
