module

public import Oka.AnalyticSpaceTestOpen
public import Oka.AnalyticSpaceReduced

/-! Every local ring is a complex quotient of a reduced analytic ambient stalk. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.AnalyticSpace
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf StalkRing RegularSequence AnalyticChart Normalize AnalyticGerm


namespace Infinitesimal
variable {X Y Z W : AnalyticSpace}
variable {U V : Type} [TopologicalSpace U] [TopologicalSpace V]
variable {A : Functions U} {B : Functions V}

structure Ambient (x : X) where
  source : Type
  [topology : TopologicalSpace source]
  [hausdorff : T2Space source]
  [compact_neighbourhoods : LocallyCompactSpace source]
  [countable : SecondCountableTopology source]
  H : Functions source
  atlas : Atlas H
  p : source
  π : baseStalk H p →+* X.LocalRing x
  onto : Function.Surjective π
  constants : ∀ z : ℂ, π (scalar atlas p z) = X.scalarAt x z

attribute [instance] Ambient.topology Ambient.hausdorff Ambient.compact_neighbourhoods Ambient.countable

theorem has_ambient (x : X) : Nonempty (Ambient x) := by
  obtain ⟨U,_,A,a,i,μ,h⟩ := X.presented x
  obtain ⟨D,hx,hD,lD,sD,b⟩ := good_open a (i x)
  let p : D := ⟨i x,hx⟩
  let e := fromOpen A.R D p
  exact ⟨{ source := D, H := onOpen A D, atlas := b, p := p
           π := (μ x).comp e.toRingHom
           onto := h.onto.comp e.surjective
           constants := fun z => (congrArg (μ x) (open_scalar a D b p z)).trans
             (h.constants.self_of_nhds z) }⟩

def ambient (x : X) : Ambient x := (has_ambient x).some

variable {x : X} (u : Ambient x)

theorem Ambient.local :
    let _ := StalkRing.isLocal (unthick u.H) u.atlas u.p
    IsLocalHom u.π := by
  let _ : IsLocalRing (baseStalk u.H u.p) :=
    StalkRing.isLocal (unthick u.H) u.atlas u.p
  exact IsLocalHom.of_surjective u.π u.onto
end Infinitesimal
end Oka.Grauert.AnalyticSpace
