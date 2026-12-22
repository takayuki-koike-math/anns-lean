module

public import Oka.AnalyticSpaceOpenBase
public import Oka.AnalyticSpaceSteinBase
public import Oka.AnalyticSpaceSteinCompose
public import Oka.AnalyticSpaceBaseFlatProducts

/-! # ANNS III.2.183, 188. Restricting a proper projection to saturated open sets -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1250000
set_option synthInstance.maxHeartbeats 220000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
namespace ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Contraction

open Set Oka Oka.Grauert Oka.Grauert.AnalyticSpace Oka.Transfer
open Oka.Grauert.AnalyticSpace.OpenPart
variable {X Y : AnalyticSpace} (f : X ⟶ Y) (V : Opens X) (U : Opens Y)
variable (e : ∀ x, x ∈ V ↔ f.base x ∈ U)

/-- Use the specified open subspace, avoiding transport along equalities of opens. -/
def onOpens (e : ∀ x, x ∈ V ↔ f.base x ∈ U) : space V ⟶ space U :=
  OpenPart.lift U (OpenPart.inclusion V ≫ f) (fun x => (e x.val).mp x.property)

theorem onOpens_comp :
    onOpens f V U e ≫ OpenPart.inclusion U = OpenPart.inclusion V ≫ f :=
  OpenPart.lift_comp U _ _

theorem onOpens_apply (x : V) :
    ((onOpens f V U e).base x).val = f.base x.val :=
  base_apply (onOpens_comp f V U e) x

theorem open_pullback :
    IsPullback (OpenPart.inclusion V) (onOpens f V U e) f (OpenPart.inclusion U) := by
  let c := (onOpens_comp f V U e).symm
  have lands (s : PullbackCone f (OpenPart.inclusion U)) (x : s.pt) :
      s.fst.base x ∈ V := (e _).mpr (by
    change (s.fst ≫ f).base x ∈ U
    rw [s.condition]
    exact (s.snd.base x).property)
  let b (s : PullbackCone f (OpenPart.inclusion U)) := OpenPart.lift V s.fst (lands s)
  have fst (s) : b s ≫ OpenPart.inclusion V = s.fst := OpenPart.lift_comp _ _ _
  refine ⟨⟨c⟩,⟨PullbackCone.IsLimit.mk c b fst ?_ ?_⟩⟩
  · intro s
    apply (cancel_mono (OpenPart.inclusion U)).mp
    rw [Category.assoc,← c,← Category.assoc,fst,s.condition]
  · intro s m d _
    exact (cancel_mono (OpenPart.inclusion V)).mp (d.trans (fst s).symm)

theorem onOpens_projection (p : SteinProjection f) :
    SteinProjection (onOpens f V U e) :=
  SteinProjection.flat (open_pullback f V U e) p (BaseChange.open_flat (immersion U))

theorem onOpens_finite {y : U} (l : (Fiber f.base y.val).Finite) :
    (Fiber (onOpens f V U e).base y).Finite := by
  apply Set.Finite.of_finite_image (f := fun x : V => x.val) _ Subtype.val_injective.injOn
  apply l.subset
  rintro _ ⟨x,hx,rfl⟩
  exact (onOpens_apply f V U e x).symm.trans (congrArg Subtype.val hx)

theorem onOpens_iso (p : SteinProjection f) (l : ∀ y ∈ U, (Fiber f.base y).Finite) :
    IsIso (onOpens f V U e) :=
  (onOpens_projection f V U e p).iso_of_finite
    (fun y => onOpens_finite f V U e (l y.val y.property))

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Contraction
