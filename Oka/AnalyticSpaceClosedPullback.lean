module

public import Oka.AnalyticSpaceClosedFactor

/-! Closed analytic inverse images are categorical pullbacks, with nilpotent structure and arbitrary analytic base change. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.AnalyticSpace
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf StalkRing RegularSequence AnalyticChart


namespace ClosedIdeal
variable {W X Y Z : AnalyticSpace}
variable (F : ClosedIdeal Y)

variable (f : X ⟶ Y)

theorem inverse_killed :
    F.Killed ((F.inverse f).inclusion ≫ f) :=
  (F.inverse_iff f _).mp (F.inverse f).killed

def map : (F.inverse f).space ⟶ F.space :=
  F.descend _ (F.inverse_killed f)

theorem square : (F.inverse f).inclusion ≫ f = F.map f ≫ F.inclusion :=
  (F.descend_comp _ (F.inverse_killed f)).symm

theorem cone (s : PullbackCone f F.inclusion) : (F.inverse f).Killed s.fst := by
  rw [F.inverse_iff f,s.condition]
  exact F.killed.comp F s.snd

def lift (s : PullbackCone f F.inclusion) : s.pt ⟶ (F.inverse f).space :=
  (F.inverse f).descend s.fst (F.cone f s)

theorem lift_fst (s : PullbackCone f F.inclusion) :
    F.lift f s ≫ (F.inverse f).inclusion = s.fst :=
  (F.inverse f).descend_comp _ _

theorem lift_snd (s : PullbackCone f F.inclusion) :
    F.lift f s ≫ F.map f = s.snd := by
  apply (cancel_mono F.inclusion).mp
  rw [Category.assoc,← F.square,← Category.assoc,F.lift_fst,s.condition]

theorem isPullback : IsPullback (F.inverse f).inclusion (F.map f) f F.inclusion :=
  ⟨⟨F.square f⟩,⟨PullbackCone.IsLimit.mk (F.square f) (F.lift f) (F.lift_fst f)
    (F.lift_snd f) (fun s _ h _ => (cancel_mono (F.inverse f).inclusion).mp
      (h.trans (F.lift_fst f s).symm))⟩⟩

theorem inverse_pow (n : ℕ) (t : (F.inverse f).space) :
    Ideal.map (f.stalkMap ((F.inverse f).inclusion.base t))
      (F.ideal (f.base ((F.inverse f).inclusion.base t)) ^ n) =
      RingHom.ker ((F.inverse f).inclusion.stalkMap t) ^ n := by
  rw [Ideal.map_pow,(F.inverse f).kernel]
  rfl
end ClosedIdeal
end Oka.Grauert.AnalyticSpace
