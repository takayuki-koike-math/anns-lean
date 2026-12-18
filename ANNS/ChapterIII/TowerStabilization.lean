module

public import ANNS.ChapterIII.LocallyFiniteBlowups

/-! # ANNS III.2.72. Over any relatively compact open subset only finitely many stages fail to be isomorphisms. -/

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

abbrev preOpen (φ : T ⟶ R) (U : Opens R.space) := (Opens.map φ.val.base).obj U

def IsoOver (φ : T ⟶ R) (U : Opens R.space) : Prop :=
  ∃ e : T.restrict (preOpen φ U) ≅ R.restrict U,
    e.hom ≫ inclusion R U = inclusion T (preOpen φ U) ≫ φ

theorem iso_on (a : Over φ A) (hu : ∀ x ∈ U, x ∉ A) : IsoOver φ U := by
  have := a.away.test (inclusion T (preOpen φ U)) (fun p ↦ hu _ p.property)
  apply compare_open
  rw [OpenLift.incl_range]
  ext x
  constructor
  · rintro ⟨p,rfl⟩
    exact p.property
  intro hx
  obtain ⟨z,rfl⟩ := a.onto x
  exact ⟨⟨z,hx⟩,rfl⟩

namespace Tower

variable (b : Tower φ A)

theorem stable (hu : IsCompact (closure (U : Set R.space))) :
    ∀ᶠ n in atTop, IsoOver (b.tail n) (preOpen (b.initial n) U) ∧
      IsoOver (b.edge n) (preOpen (b.initial n) U) := by
  filter_upwards [b.finite _ hu] with n hn
  obtain ⟨B,hb,ht,he⟩ := hn
  have h : ∀ x ∈ preOpen (b.initial n) U, x ∉ B :=
    fun _ hx hm ↦ (hb hm).2 (subset_closure hx)
  exact ⟨iso_on ht h,iso_on he h⟩

theorem locally_finite (hu : IsCompact (closure (U : Set R.space))) :
    {n : ℕ | ¬ IsoOver (b.edge n) (preOpen (b.initial n) U)}.Finite := by
  obtain ⟨m,hm⟩ := eventually_atTop.1 (b.stable hu)
  exact (Set.finite_Iio m).subset fun n hn ↦ lt_of_not_ge fun h ↦ hn (hm n h).2

end Tower

end Resolution

end AnalyticGeometry

end ANNS.ChapterIII.ComplexGeometry
