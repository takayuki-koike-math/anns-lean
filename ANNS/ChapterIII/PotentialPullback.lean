module

public import ANNS.ChapterIII.PullPotentials

/-! # ANNS III.2.100. Existence, uniqueness, identity and composition of the pullback on coordinate domains -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1350000
set_option synthInstance.maxHeartbeats 210000
namespace ANNS.ChapterIII.Plurisubharmonic.PotentialCurrent

open MeasureTheory Metric Filter Set ComplexTangent Bidegree TopologicalSpace
open scoped Topology ContDiff Classical ComplexOrder ComplexConjugate TensorProduct
open Positivity OneOne Hypersurface MeasureCoefficients Plurisubharmonic.Representation
open ComplexGeometry.AnalyticGeometry.Integration.Lelong (projection_separates
  projection_exists rowAction_matrix rowAction dir Matrix11 CoeffCurrent)

variable {n m k : ℕ} {Ω U V : Opens (H n)} {W : Opens (H m)}
    {f g r : H n → ℝ} {u v w : H n → WithBot ℝ} {x : H n}

open ComplexGeometry.Atlas (NontrivialComponents)

variable {F : H m → H n} {S : CoeffCurrent Ω} {T : CoeffCurrent W}

theorem pullback (hu : HasPotential S u) (hF : AnalyticOnNhd ℂ F W)
    (hm : MapsTo F W Ω) (ha : NontrivialComponents W (u ∘ F)) :
    Pull F S (current W (u ∘ F)) :=
  ⟨hF,hm,_,hu,hu.1.pull hF hm ha,rfl⟩

theorem pull_iff (hu : HasPotential S u) (hF : AnalyticOnNhd ℂ F W)
    (hm : MapsTo F W Ω) :
    (∃! T : CoeffCurrent W,Pull F S T) ↔ NontrivialComponents W (u ∘ F) := by
  constructor
  · rintro ⟨_,⟨_,_,v,⟨hv,he⟩,hp,_⟩,_⟩
    exact (((current_eq hv hu.1).mp (he.symm.trans hu.2)).comp hF hm).admissible.mp
      ((admissible_iff hp.psh).mp hp)
  intro ha
  have h := pullback hu hF hm ha
  exact ⟨_,h,fun _ ht ↦ ht.unique h⟩

theorem identity (hu : HasPotential S u) : Pull id S S :=
  ⟨fun _ _ ↦ analyticAt_id,mapsTo_id _,_,hu,hu⟩

theorem Pull.potential (ht : Pull F S T) (hu : HasPotential S u) :
    HasPotential T (u ∘ F) := by
  obtain ⟨hF,hm,v,⟨hv,he⟩,hp,rfl⟩ := ht
  exact independent hv hu.1 (he.symm.trans hu.2) hF hm ((admissible_iff hp.psh).mp hp)

theorem Pull.comp {V : Opens (H k)} {G : H k → H m} {R : CoeffCurrent V}
    (ht : Pull F S T) (hr : Pull G T R) : Pull (F ∘ G) S R := by
  obtain ⟨hF,hm,u,hu,h⟩ := ht
  exact ⟨fun z hz ↦ (hF _ (hr.2.1 hz)).comp (hr.1 _ hz),hm.comp hr.2.1,_,hu,
    hr.potential h⟩

theorem Pull.restriction (ht : Pull F S T) (hu : HasPotential S u)
    {V : Opens (H m)} (hi : V ≤ W) : Pull F S (current V (u ∘ F)) :=
  ⟨fun z hz ↦ ht.1 z (hi hz),fun _ hz ↦ ht.2.1 (hi hz),_,hu,
    (ht.potential hu).1.mono hi,rfl⟩

end ANNS.ChapterIII.Plurisubharmonic.PotentialCurrent
