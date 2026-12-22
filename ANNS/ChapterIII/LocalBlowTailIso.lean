module

public import ANNS.ChapterIII.LocalBlowMiddle

/-! # ANNS III.2.71–72. Proper comparison maps and eventual isomorphisms of both tails and transitions -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1220000
set_option synthInstance.maxHeartbeats 246000

namespace ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.LocalBlowups

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite AlgebraicGeometry
open ANNS.ChapterII ANNS.ChapterII.Ringed LocRingSpC Filter Set
open scoped Topology Classical
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 7400
variable {R T S L : LocRingSpC} {n m : ℕ}
open Modification IdentityGluing Cartier Cartier.Pullback LocalEquation
attribute [local instance] OpenLift.incl_open IdentityGluing.Square.immersion
variable {G N Q P : LocRingSpC} {d k : ℕ} {ι : Type}
variable {π : G ⟶ R} {i : T ⟶ R} {ρ : S ⟶ T} {b : L ⟶ R}
variable {ψ : N ⟶ G} {j : L ⟶ T} {φ : Q ⟶ L} {σ : N ⟶ T}
variable {U V : Opens R.space} {W K Z : Set R.space} {A B : Set T.space}
variable {X : Set G.space}
open Reduction OpenRestriction PointPrincipal Crossings
open Monomial.Separation Parallel
attribute [local instance] Chart.opened
variable {C D E : Chart W} {P₀ : ι → Chart W}
variable {τ : N ⟶ R} {p q : T ⟶ G} {s : Stabilizing W}

theorem iso_region [LocallyRingedSpace.IsOpenImmersion i.val]
    (D : Square i (𝟙 T) π) (u : (U : Set R.space) ⊆ range i.val.base) :
    IsoOver π U := by
  let j := inclusion G (preOpen π U)
  obtain ⟨f,hf,e⟩ := sub_open j D.lift (by
    rw [D.full]
    rintro _ ⟨x,rfl⟩
    exact u x.property)
  have t : j ≫ π = f ≫ i := by rw [← e,Category.assoc,D.on_id]
  have k : LocallyRingedSpace.IsOpenImmersion (j ≫ π).val := by rw [t]; exact comp_open _ _
  apply compare_open (j ≫ π) (inclusion R U)
  rw [OpenLift.incl_range]
  ext x
  constructor
  · rintro ⟨y,rfl⟩
    exact y.property
  intro hx
  obtain ⟨y,rfl⟩ := u hx
  have l : π.val.base (D.lift.val.base y) = i.val.base y := D.point y
  exact ⟨⟨D.lift.val.base y,show π.val.base (D.lift.val.base y) ∈ U from l.symm ▸ hx⟩,l⟩

namespace Stabilizing
variable (s : Stabilizing W)

theorem tail_over (b : Over π W) (a : Restricts π s.chart) (n : ℕ) :
    Over (s.tail b a n) ((s.map n).val.base ⁻¹' W) :=
  over_factor (s.initial n).modification b (s.factor b a n)

def tail_identity (b : Over π W) (a : Restricts π s.chart) (n : ℕ)
    (D : Square (s.chart n).incl (s.chart n).proj π) :
    Square (s.square n).lift (𝟙 _) (s.tail b a n) where
  lift := D.lift
  immersion := D.immersion
  comm := (s.tail_square b a n D).trans (Category.id_comp _).symm
  full := by
    rw [D.full,(s.square n).full,← preimage_comp]
    exact congrArg (fun f : G ⟶ R => f.val.base ⁻¹' range (s.chart n).incl.val.base)
      (s.factor b a n).symm

theorem tails_stable (b : Over π W) (a : Restricts π s.chart)
    (h : IsCompact (closure (U : Set R.space))) :
    ∀ᶠ n in atTop, IsoOver (s.tail b a n) (preOpen (s.map n) U) ∧
      IsoOver (s.edge n) (preOpen (s.map n) U) := by
  obtain ⟨m,v⟩ := s.compatible.compact s.cover h
  rw [s.chart_region] at v
  refine eventually_atTop.2 ⟨m,fun n e => ?_⟩
  have u : (U : Set R.space) ⊆ s.region n := subset_closure.trans (v.trans (s.increases e))
  constructor
  · apply iso_region (s.tail_identity b a n (a n).some)
    rw [(s.square n).full]
    rw [← s.chart_region] at u
    exact preimage_mono u
  obtain ⟨X,p,t⟩ := s.outside n
  exact iso_on p fun x hx r => t x r (u hx)

end Stabilizing

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.LocalBlowups
