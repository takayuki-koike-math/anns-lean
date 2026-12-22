module

public import ANNS.ChapterIII.StableStep

/-! # ANNS III.2.72. Constructing a modification from stabilizing stages -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 450000
set_option synthInstance.maxHeartbeats 245000
set_option maxRecDepth 5600

namespace ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Stationary
open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite AlgebraicGeometry
open ANNS.ChapterII ANNS.ChapterII.Ringed LocRingSpC Filter Set
open scoped Topology Classical
open Modification Cartier Cartier.Pullback
open ANNS.ChapterIII.Coherence
open StrictBlowup Reduction Crossings IdentityGluing
attribute [local instance] OpenLift.incl_open Square.immersion

variable {R T S G L N M : LocRingSpC}
  {i : T ⟶ R} [LocallyRingedSpace.IsOpenImmersion i.val]
  {W : Set R.space}
  {ρ : S ⟶ T} {π : G ⟶ R} {σ : L ⟶ T} {τ : N ⟶ R}

namespace Stages

variable {b : Stages R W} {n m : ℕ} {B : Set (b.level n).space}

def Good (b : Stages R W) (V : Opens R.space) (n : ℕ) : Prop :=
  Crossings.Simple ((b.level n).restrict (preOpen (b.initial n) V))
    ((inclusion (b.level n) (preOpen (b.initial n) V) ≫ b.initial n).val.base ⁻¹' W)

variable {V U : Opens R.space}

theorem Good.step (h : b.Good V n)
    (a : ∃ Z ⊆ (b.initial n).val.base ⁻¹' (W \ (V : Set R.space)), Over (b.edge n) Z) :
    b.Good V (n+1) := by
  obtain ⟨Z,hs,m⟩ := a
  let i := inclusion (b.level n) (preOpen (b.initial n) V)
  let j := inclusion (b.level (n+1)) (preOpen (b.initial (n+1)) V)
  have e : (j ≫ b.edge n) ≫ b.initial n = j ≫ b.initial (n+1) := by
    rw [Category.assoc,← b.next n]
  have hv (x) : (b.initial n).val.base ((j ≫ b.edge n).val.base x) ∈ V := by
    change ((j ≫ b.edge n) ≫ b.initial n).val.base x ∈ V
    rw [e]
    exact x.property
  have ho := m.away.test j fun x hx => (hs hx).2 (hv x)
  have sub : range (j ≫ b.edge n).val.base ⊆ range i.val.base := by
    rw [OpenLift.incl_range]
    exact range_subset_iff.mpr hv
  obtain ⟨u,hu,eq⟩ := sub_open (j ≫ b.edge n) i sub
  have hu' : u ≫ i ≫ b.initial n = j ≫ b.initial (n+1) := by
    rw [← Category.assoc,eq,e]
  change Crossings.Simple _ ((j ≫ b.initial (n+1)).val.base ⁻¹' W)
  rw [← hu']
  exact OpenRestriction.simple u h

theorem Good.restrict (h : b.Good V n) (s : SmoothOff R W)
    (sub : (U : Set R.space) ∩ W ⊆ (V : Set R.space)) : b.Good U n := by
  let m := b.initial_over n
  let i := inclusion (b.level n) (preOpen (b.initial n) (V ⊔ outside m.analytic))
  let j := inclusion (b.level n) (preOpen (b.initial n) U)
  have eq : range j.val.base ⊆ range i.val.base := by
    rw [OpenLift.incl_range,OpenLift.incl_range]
    intro x hx
    by_cases hw : (b.initial n).val.base x ∈ W
    · exact Or.inl (sub ⟨hx,hw⟩)
    exact Or.inr hw
  obtain ⟨u,hu,e⟩ := sub_open j i eq
  change Crossings.Simple _ ((j ≫ b.initial n).val.base ⁻¹' W)
  rw [← e,Category.assoc]
  exact OpenRestriction.simple u (extend_simple m s V h)

theorem finishes_of_settles (s : SmoothOff R W)
    (a : ∀ K : Set R.space, K ⊆ W → IsCompact K → b.SettlesOn K) :
    b.Finishes := by
  intro U hu
  obtain ⟨V,hv,n,t,g⟩ := a (closure (U : Set R.space) ∩ W)
    inter_subset_right (hu.inter_right (analytic_closed b.analytic))
  apply Filter.Eventually.frequently
  filter_upwards [eventually_ge_atTop n] with m hm
  have h : b.Good V m := by
    induction m,hm using Nat.le_induction with
    | base => exact t
    | succ m hm ih => exact ih.step (g m hm)
  exact h.restrict s fun x hx => hv ⟨subset_closure hx.1,hx.2⟩

end Stages

/-- III.2.72 is equivalent to this finite-stage condition over compact
subsets of the singular locus. Only individual later edges occur. -/
theorem resolved_iff_settles :
    Parallel.Resolved R ↔ ∃ b : Stages R (singular R),
      ∀ K : Set R.space, K ⊆ singular R → IsCompact K → b.SettlesOn K := by
  constructor
  · intro h
    obtain ⟨b,a⟩ := resolved_iff_exhausts.mp h
    exact ⟨b,fun K _ hk => (a K hk).settles⟩
  rintro ⟨b,a⟩
  exact resolved_iff_escape.mpr ⟨b,Stages.escapes_of_settles a,
    Stages.finishes_of_settles (singular_smooth_off R) a⟩


end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Stationary
