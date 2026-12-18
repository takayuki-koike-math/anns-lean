module

public import Oka.AnalyticSpaceTestAmbient
public import Oka.AnalyticSpaceTestMaps

/-! Descent of a local Artin-valued point from a chosen reduced ambient chart. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.AnalyticSpace
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf StalkRing RegularSequence AnalyticChart Normalize AnalyticGerm


namespace Infinitesimal
variable {W X Y Z : AnalyticSpace}

variable {x : X} {D : AnalyticSpace} [Subsingleton D] {t : D}
variable {C : Type} [CommRing C]

def Factors (α : X.LocalRing x →+* C) (v : D.LocalRing t →+* C) : Prop :=
  ∃ (f : D ⟶ X) (e : f.base t = x), ∀ s, v (f.atPoint t e s) = α s

theorem factors (α : X.LocalRing x →+* C) (l : IsLocalHom α)
    (v : D.LocalRing t →+* C) (i : Function.Injective v)
    (u : Ambient x) (a : baseStalk u.H u.p →+* D.LocalRing t)
    (k : ∀ r, v (a r) = α (u.π r)) (e : ∀ z, a (scalar u.atlas u.p z) = D.scalarAt t z) :
    Factors α v := by
  have h : RingHom.ker u.π ≤ RingHom.ker a := by
    intro s hs
    exact i (by rw [k,show u.π s = 0 from hs,map_zero,map_zero])
  let φ := u.π.liftOfSurjective u.onto ⟨a,h⟩
  have w (r) : φ (u.π r) = a r :=
    DFunLike.congr_fun (RingHom.liftOfSurjective_comp u.π u.onto ⟨a,h⟩) r
  have eq (s) : v (φ s) = α s := by
    obtain ⟨r,rfl⟩ := u.onto s
    rw [w,k]
  have loc : IsLocalHom φ := by
    constructor
    intro s hs
    exact l.map_nonunit s ((eq s) ▸ hs.map v)
  have c (z) : φ (X.scalarAt x z) = D.scalarAt t z := by
    rw [← u.constants,w,e]
  obtain ⟨g,d,q⟩ := of_local φ loc c
  exact ⟨g,d,fun s => (congrArg v (DFunLike.congr_fun q s)).trans (eq s)⟩
end Infinitesimal
end Oka.Grauert.AnalyticSpace
