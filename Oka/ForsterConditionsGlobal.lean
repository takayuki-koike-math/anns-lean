module

public import Oka.ForsterConditions
public import Oka.ForsterPointValue
public import Oka.IdealSteinGlobal

/-! Local conditions on a cover agree with conditions on all germs of its global representative, also for ideals. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Forster
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer AnalyticSheaf Stein AnalyticSpace ComplexStalk LocalRank
variable {X : AnalyticSpace} {M : SheafOfModules.{0} X.R} {n d : ℕ} {x : X}

def Conditions.Holds (L : Conditions M) (s : Sec M ⊤) : Prop :=
  ∀ x : X, atGerm s x ∈ L x

namespace FrameCover
variable (C : FrameCover M n d) (L : Conditions M)

theorem constrained_iff {u : C.Parameters} {s : Sec M ⊤} (h : C.Represents u.val s) :
    u.val ∈ C.constrained L ↔ Conditions.Holds L s := by
  constructor
  · intro t x
    obtain ⟨i,l⟩ := C.cover x
    rw [← h i x l]
    exact t.2 i x l
  · intro t
    refine ⟨u.property,?_⟩
    intro i x l
    rw [h i x l]
    exact t x

theorem lift_allowed {s : Sec M ⊤} (h : Conditions.Holds L s) :
    ∃ u : C.Allowed L, C.Represents u.val s := by
  obtain ⟨a,ha⟩ := C.lift s
  exact ⟨⟨a,(C.constrained_iff L ha).mpr h⟩,ha⟩

theorem realize_allowed (u : C.Allowed L) :
    ∃ s : Sec M ⊤, C.Represents u.val s ∧ Conditions.Holds L s := by
  obtain ⟨s,hs⟩ := C.realize (⟨u.val,u.property.1⟩ : C.Parameters)
  exact ⟨s,hs,(C.constrained_iff L (u := ⟨u.val,u.property.1⟩) hs).mp u.property⟩

end FrameCover

open First _root_.Oka.Grauert.Nullstellensatz

def ideals (X : AnalyticSpace) (P : IdealFamily.Ideals X.R) : Conditions (unit X) :=
  fun x => let _ := StalkModule.structureAt X.scalars (unit X) x
           Submodule.comap (unitEquiv X.scalars x).symm.toLinearMap (P x)

theorem holds_ideals (P : IdealFamily.Ideals X.R) (s : Coeff X.R ⊤) :
    Conditions.Holds (ideals X P) s ↔ s ∈ IdealFamily.sections P := by
  rw [IdealFamily.mem_sections]
  apply forall_congr'
  intro x
  let _ := StalkModule.structureAt X.scalars (unit X) x
  change (unitEquiv X.scalars x).symm (JetInterpolation.atPoint X.scalars (unit X) x s) ∈
    P x ↔ _
  rw [← unitEquiv_global X.scalars x s,LinearEquiv.symm_apply_apply]
end Oka.Grauert.Forster
