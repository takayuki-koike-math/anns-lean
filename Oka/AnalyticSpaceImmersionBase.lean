module

public import Oka.AnalyticSpaceImmersionIdeal
public import Oka.AnalyticSpaceClosedPullback

/-! Pulling back every closed immersion, including an unpresented embedding, and identifying the kernel after base change. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.AnalyticSpace
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf StalkRing RegularSequence AnalyticChart
variable {W X Y Z : AnalyticSpace}

namespace ClosedImmersion
variable {i : Z ⟶ Y} (k : ClosedImmersion i)

def descend (f : X ⟶ Y) (h : k.defining.Killed f) : X ⟶ Z :=
  ((k.criterion f).mpr h).exists.choose

theorem descend_comp (f : X ⟶ Y) (h : k.defining.Killed f) :
    k.descend f h ≫ i = f :=
  ((k.criterion f).mpr h).exists.choose_spec

variable (f : X ⟶ Y)
abbrev inverse := k.defining.inverse f

abbrev map : (k.inverse f).space ⟶ Z :=
  k.descend _ (k.defining.inverse_killed f)

theorem square : (k.inverse f).inclusion ≫ f = k.map f ≫ i :=
  (k.descend_comp _ (k.defining.inverse_killed f)).symm

theorem cone (s : PullbackCone f i) : (k.inverse f).Killed s.fst := by
  apply (k.defining.inverse_iff f _).mpr
  rw [s.condition]
  exact (k.criterion _).mp ⟨s.snd,rfl,fun a e => by
    let _ := k.mono
    exact (cancel_mono i).mp e⟩

def lift (s : PullbackCone f i) : s.pt ⟶ (k.inverse f).space :=
  (k.inverse f).descend s.fst (k.cone f s)

theorem lift_fst (s : PullbackCone f i) :
    k.lift f s ≫ (k.inverse f).inclusion = s.fst :=
  (k.inverse f).descend_comp _ _

theorem lift_snd (s : PullbackCone f i) :
    k.lift f s ≫ k.map f = s.snd := by
  let _ := k.mono
  apply (cancel_mono i).mp
  rw [Category.assoc,← k.square,← Category.assoc,k.lift_fst,s.condition]

theorem isPullback : IsPullback (k.inverse f).inclusion (k.map f) f i :=
  ⟨⟨k.square f⟩,⟨PullbackCone.IsLimit.mk (k.square f) (k.lift f) (k.lift_fst f)
    (k.lift_snd f) (fun s _ h _ => (cancel_mono (k.inverse f).inclusion).mp
      (h.trans (k.lift_fst f s).symm))⟩⟩

theorem kernel (t : (k.inverse f).space) :
    RingHom.ker ((k.inverse f).inclusion.stalkMap t) =
      Ideal.map (f.atPoint ((k.inverse f).inclusion.base t)
        (show f.base ((k.inverse f).inclusion.base t) = i.base ((k.map f).base t) from
          base_apply (k.square f) t)) (RingHom.ker (i.stalkMap ((k.map f).base t))) := by
  rw [(k.inverse f).kernel,← k.defining_kernel]
  have w (x : X) {y : Y} (e : f.base x = y) :
      (k.inverse f).ideal x = Ideal.map (f.atPoint x e) (k.defining.ideal y) := by
    subst y
    rfl
  exact w _ _
end ClosedImmersion
end Oka.Grauert.AnalyticSpace
