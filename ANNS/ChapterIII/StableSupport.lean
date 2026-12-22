module

public import ANNS.ChapterIII.StableStages
public import ANNS.ChapterIII.LimitGluingLift

/-! # ANNS III.2.72. Constructing a modification from stabilizing stages -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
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

variable (b : Stages R W)

/-- No final space is needed to test stationarity outside B. The open
part of a finite stage has to lift to every individual stage. -/
def Settled (n : ℕ) (B : Set (b.level n).space) : Prop :=
  ∃ a : Over (b.edge n) B, ∀ m,
    ∃ g : (b.level n).restrict (outside a.analytic) ⟶ b.level m,
      g ≫ b.initial m = (b.level n).inclusion (outside a.analytic) ≫ b.initial n

/-- On each compact set, sufficiently late changes are confined over W
away from the set. All quantifiers use only finite stages. -/
def Stabilizes : Prop :=
  ∀ K : Set R.space, IsCompact K → ∀ᶠ n in atTop,
    ∃ B ⊆ (b.initial n).val.base ⁻¹' (W \ K), b.Settled n B

def test : LimitGluing.Test R where
  accepts := b.Admits
  restrict i _ _ a := a.restrict i

variable {b} {n : ℕ} {B : Set (b.level n).space}

theorem Settled.admits (s : b.Settled n B)
    {L : LocRingSpC} (u : L ⟶ b.level n) [LocallyRingedSpace.IsOpenImmersion u.val]
    (h : ∀ x : L.space, u.val.base x ∉ B) :
    b.Admits (u ≫ b.initial n) := by
  have g := b.initial_over n
  refine ⟨ReducedFunctions.reduced_open u g.sourceReduced,
    g.dense.preimage (embedding u).isOpenMap,?_⟩
  intro m
  obtain ⟨a,A⟩ := s
  obtain ⟨v,e⟩ := A m
  let i := inclusion (b.level n) (outside a.analytic)
  have sub : range u.val.base ⊆ range i.val.base := by
    rw [OpenLift.incl_range]
    exact range_subset_iff.mpr h
  exact ⟨OpenLift.factor i u sub ≫ v,by
    rw [Category.assoc,e,← Category.assoc,OpenLift.factor_comp]⟩

end Stages


end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Stationary
