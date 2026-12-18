module

public import ANNS.ChapterIII.StalkModel
public import ANNS.ChapterIII.ReductionRegularSet
public import ANNS.ChapterIII.RegularBranchPiece

/-! # ANNS III.2.52. The nonreduced part of the singular locus -/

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

namespace SingularLocus

open Reduction DefiningIdeal Components

/-- Support of the nilradical as a module, distinct from the zero set of that ideal. -/
def nilSupport (R : LocRingSpC) : Set R.space := {x | (nil R).atPoint x ≠ ⊥}

theorem reduced_iff : x ∉ nilSupport R ↔ IsReduced (LocalRing R x) := by
  change ¬ (nil R).atPoint x ≠ ⊥ ↔ _
  rw [not_not,Reduction.atPoint]
  constructor
  · intro e
    exact ⟨fun z hz ↦ Ideal.mem_bot.mp (e.le hz)⟩
  intro h
  exact Ideal.radical_bot_of_isReduced

theorem compare (h : IsComplexSpace R) (hx : x ∉ nilSupport R) :
    ModeledAt R x n ↔ ModeledAt (object R) ((topology R).symm x) n := by
  let p : (zero R).base := (zeroIso R).hom.val.base x
  let q : (nil R).base := (topology R).symm x
  have he : p.val = x := congrArg (fun g : R ⟶ R ↦ g.val.base x) (zeroIso_comp R)
  have hq : p.val = q.val := he
  have e : (zero R).atPoint x = (nil R).atPoint x :=
    (zero_atPoint _).trans (not_not.mp hx).symm
  have hz := (zero R).finite_iff.mp (zero_coherent h.coherent).1 x
  have hn := (nil R).finite_iff.mp (nil_coherent h).1 x
  constructor
  · intro hm
    exact StalkComparison.of_eq (nil R) (zero R) q p hq.symm hn hz e.symm
      (hm.ofIsoAt (zeroIso R) rfl)
  intro hm
  have hu := StalkComparison.of_eq (zero R) (nil R) p q hq
    (he.symm ▸ hz) (he.symm ▸ hn) (he.symm ▸ e) hm
  exact hu.ofIsoAt (zeroIso R).symm
    (congrArg (fun g : R ⟶ R ↦ g.val.base x) (zeroIso R).hom_inv_id)

theorem regular_iff (h : IsComplexSpace R) :
    NonSingularAt R x ↔ x ∈ regularSet R ∧ x ∉ nilSupport R := by
  constructor
  · intro hx
    have := Components.domain hx
    have hz : x ∉ nilSupport R := reduced_iff.mpr inferInstance
    exact ⟨⟨hx.choose,(compare h hz).mp hx.choose_spec⟩,hz⟩
  rintro ⟨⟨n,hn⟩,hz⟩
  exact ⟨n,(compare h hz).mpr hn⟩

theorem decomposition (h : IsComplexSpace R) :
    singular R = (topology R).symm ⁻¹' singular (object R) ∪ nilSupport R := by
  ext p
  change ¬ NonSingularAt R p ↔ p ∉ regularSet R ∨ p ∈ nilSupport R
  rw [regular_iff h]
  tauto

theorem regular_eq (h : IsComplexSpace R) (hr : Reduced R) : regular R = regularSet R := by
  ext p
  exact (regular_iff h).trans (and_iff_left (reduced_iff.mpr (hr p)))

theorem dense (h : IsComplexSpace R) (hr : Reduced R) : Dense (regular R) := by
  rw [regular_eq h hr]
  exact regularSet_dense h

end SingularLocus

end AnalyticGeometry

end ANNS.ChapterIII.ComplexGeometry
