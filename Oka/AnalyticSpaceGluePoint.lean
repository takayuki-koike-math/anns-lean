module

public import Oka.AnalyticSpaceOpenBase

/-! Bookkeeping of a single image point together with its full homomorphism of local rings. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.AnalyticSpace
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf StalkRing RegularSequence AnalyticChart Locality Stein.Open
variable {W X Y Z : AnalyticSpace}

structure PointData {X : AnalyticSpace} (x : X) (Y : AnalyticSpace) where
  target : Y
  hom : Y.LocalRing target →+* X.LocalRing x

def Hom.data (f : Hom X Y) (x : X) : PointData x Y := ⟨f.base x,f.stalkMap x⟩

namespace PointData
variable {x : X} {y : Y} {t : W} {z : Z}

def pre (u : W.LocalRing t →+* X.LocalRing x) (d : PointData t Y) : PointData x Y :=
  ⟨d.target,u.comp d.hom⟩

theorem pre_inj {u : W.LocalRing t →+* X.LocalRing x} (h : Function.Injective u) :
    Function.Injective (pre (Y := Y) u) := by
  rintro ⟨p,a⟩ ⟨q,b⟩ e
  have w : p = q := congrArg target e
  subst q
  have r : u.comp a = u.comp b := (PointData.mk.inj e).2 |> eq_of_heq
  exact congrArg (PointData.mk p) (RingHom.ext fun s => h (DFunLike.congr_fun r s))

theorem pre_comp (v : X.LocalRing x →+* Z.LocalRing z) (u : W.LocalRing t →+* X.LocalRing x)
    (d : PointData t Y) : pre v (pre u d) = pre (v.comp u) d := rfl

theorem pre_data (f : X ⟶ W) (g : W ⟶ Y) (e : f.base x = t) :
    pre (f.atPoint x e) (g.data t) = (f ≫ g).data x := by
  subst t
  exact congrArg (PointData.mk _) (RingHom.ext fun s => (comp_stalk f g x s).symm)

theorem pre_at {f : X ⟶ W} {g : W ⟶ Z} (e : f.base x = t) (h : g.base t = z)
    (k : (f ≫ g).base x = z) (d : PointData z Y) :
    pre (f.atPoint x e) (pre (g.atPoint t h) d) = pre ((f ≫ g).atPoint x k) d := by
  rw [pre_comp]
  exact congrArg (fun u => pre u d) (RingHom.ext fun s => (at_comp f g x e h k s).symm)

theorem agreement {d b : PointData x Y} (e : d = b)
    {U : Opens Y} (p : d.target ∈ U) (q : b.target ∈ U) (s : Coeff Y.R U) :
    d.hom (germ Y.R p s) = b.hom (germ Y.R q s) := by subst b; rfl

theorem hom_ext {f g : X ⟶ Y} (e : ∀ x, f.data x = g.data x) : f = g :=
  Hom.ext (fun x => congrArg target (e x)) fun x _ p q s => agreement (e x) p q s
end PointData
end Oka.Grauert.AnalyticSpace
