module

public import ANNS.ChapterIII.ParallelSpace

/-! # ANNS III.2.71–72. The disjoint union as a locally ringed space over the complex numbers -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2250000
set_option synthInstance.maxHeartbeats 246000

namespace ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Parallel

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite AlgebraicGeometry
open ANNS.ChapterII ANNS.ChapterII.Ringed LocRingSpC Filter Set
open scoped Topology Classical
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 7400
open Modification IdentityGluing Cartier Cartier.Pullback
open ANNS.ChapterIII.Coherence
open StrictBlowup Reduction Crossings
attribute [local instance] OpenLift.incl_open IdentityGluing.Square.immersion
variable {R T S L G : LocRingSpC} {ι : Type} {n k : ℕ}
variable {π : T ⟶ R} {Z : Set R.space}

/-- The maps to a common base specify the scalar action and will
later distinguish the summands by disjoint open subsets. -/
structure Family (ι : Type) (R : LocRingSpC) where
  obj : ι → LocRingSpC
  proj : ∀ i, obj i ⟶ R

variable (P : Family ι R)

def Family.down : sumSpace P.obj ⟶ R.space :=
  descend P.obj (fun i => (P.proj i).val)

theorem Family.leg_down (i : ι) : leg P.obj i ≫ P.down = (P.proj i).val :=
  descend_leg P.obj (fun i => (P.proj i).val) i

def Family.total : LocRingSpC where
  space := sumSpace P.obj
  scalar := OverBase.scalar (R := R) P.down
  residue_surj x := by
    obtain ⟨i,z,rfl⟩ := cover P.obj x
    exact OverBase.residue P.down (leg P.obj i) (P.proj i) (P.leg_down i) z

def Family.enter (i : ι) : P.obj i ⟶ P.total :=
  ⟨leg P.obj i,OverBase.constants P.down (leg P.obj i) (P.proj i) (P.leg_down i)⟩

theorem Family.open_enter (i : ι) :
    LocallyRingedSpace.IsOpenImmersion (P.enter i).val := leg_open _ _

theorem Family.covered (x : P.total.space) :
    ∃ (i : ι) (p : (P.obj i).space), (P.enter i).val.base p = x :=
  cover P.obj x

def Family.projection : P.total ⟶ R := ⟨P.down,fun _ => rfl⟩

theorem Family.enter_projection (i : ι) : P.enter i ≫ P.projection = P.proj i :=
  Subtype.ext (P.leg_down i)

theorem Family.project (i : ι) (z : (P.obj i).space) :
    P.projection.val.base ((P.enter i).val.base z) = (P.proj i).val.base z :=
  congrArg (fun f : P.obj i ⟶ R => f.val.base z) (P.enter_projection i)

theorem Family.ext {f g : P.total ⟶ T} (h : ∀ i, P.enter i ≫ f = P.enter i ≫ g) : f = g :=
  Subtype.ext (sum_ext P.obj fun i => congrArg Subtype.val (h i))

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Parallel
