module

public import ANNS.ChapterIII.CompactSingularLocus
public import ANNS.ChapterIII.EffectiveResolution

/-! # ANNS III.2.72. No external input is required when the space is already nonsingular. -/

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

namespace Resolution

open LocRingSpC Modification Cartier Cartier.Pullback

attribute [local instance] OpenLift.incl_open

variable {S L : LocRingSpC} {φ : T ⟶ R} {ψ : S ⟶ T} {I : DefiningIdeal R}

open Reduction

def Tower.identity (h : IsComplexSpace R) (hr : Reduced R) (A : Set R.space) :
    Tower (𝟙 R) A where
  level _ := R
  initial _ := 𝟙 R
  edge _ := 𝟙 R
  tail _ := 𝟙 R
  start := identity_over h hr
  next _ := (Category.id_comp _).symm
  stage _ := Or.inl (identity_over h hr)
  compatible _ := (Category.id_comp _).symm
  factor _ := (Category.id_comp _).symm
  finite _ _ := Eventually.of_forall fun _ ↦
    ⟨∅,empty_subset _,identity_over h hr,identity_over h hr⟩

theorem smooth_singular (h : IsComplexManifold R) : singular R = ∅ :=
  Set.eq_empty_iff_forall_notMem.mpr fun p hp ↦ hp (h.chart p)

theorem resolve_smooth (h : IsComplexManifold R) :
    LogResolution (singularIdeal R) (𝟙 R) := by
  rw [singularIdeal,smooth_singular h]
  exact unit_log h

theorem resolve_unit_iff (h : IsComplexSpace R) :
    singularIdeal R = unitIdeal R ↔ IsComplexManifold R := by
  constructor
  · intro he
    have hs := singular_support h
    rw [he,unit_support] at hs
    exact (manifold_iff_nonSingular h).mpr fun p ↦
      by_contra fun hn ↦ (show p ∉ (∅ : Set R.space) from notMem_empty _)
        (hs.ge (show p ∈ singular R from hn))
  intro g
  rw [singularIdeal,smooth_singular g]

end Resolution

end AnalyticGeometry

end ANNS.ChapterIII.ComplexGeometry
