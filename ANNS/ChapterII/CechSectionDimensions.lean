module

public import ANNS.ChapterII.CechSectionScalars

/-! # ANNS II.3.118. Finite-dimensional Hausdorff Čech quotients at every finite good stage. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite

namespace ANNS.ChapterII.OrderedCech.Comparison.FrechetCech.Scalars

open Topology
open scoped Classical
universe u
variable {X : TopCat.{u}} {ι κ : Type u} {Z : Set X} {F : AbSheaf X} {L : Opens X → Prop}
open TopologicalComparison
variable (v : Scalars F) {U : ι → Opens X}


variable [Finite ι] (hf : v.FiniteOnContractibles) (hg : Good U) (q : ℕ)
include hf hg

theorem cochains_finite :
    letI := v.spaces
    FiniteDimensional ℂ (A F U q) := by
  let := v.spaces
  have : ∀ t : Fin (q+1) → ι, FiniteDimensional ℂ (S F.obj (meet U t)) :=
    v.finite hf hg q
  exact inferInstanceAs (FiniteDimensional ℂ (∀ t : Fin (q+1) → ι, S F.obj (meet U t)))

theorem quotient_finite :
    letI := v.spaces
    FiniteDimensional ℂ (Q F U q) := by
  let := v.spaces
  have := v.cochains_finite hf hg q
  exact inferInstanceAs (FiniteDimensional ℂ (Zc F U q ⧸ Bc F U q))

theorem boundaries_closed :
    letI := v.spaces
    IsClosed (Bc F U q : Set (Zc F U q)) := by
  let := v.spaces
  have := v.cochains_finite hf hg q
  obtain ⟨_,ht,_,_,hp⟩ := cycle_spaces F U (v.frechet hf hg) q
  exact (Bc F U q).isClosed_of_finiteDimensional

theorem hausdorff :
    letI := v.spaces
    T2Space (Q F U q) := by
  let := v.spaces
  exact (hausdorff_iff F U q).mpr (v.boundaries_closed hf hg q)

theorem finite_frechet :
    letI := v.spaces
    letI := ANNS.Frechet.quotientUniformity (Bc F U q)
    Frechet (Q F U q) := by
  let := v.spaces
  exact quotient_frechet F U (v.frechet hf hg) q (v.hausdorff hf hg q)

end ANNS.ChapterII.OrderedCech.Comparison.FrechetCech.Scalars
