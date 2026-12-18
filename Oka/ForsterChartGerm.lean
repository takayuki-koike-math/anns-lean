module

public import Oka.ForsterShrink
public import Oka.AnalyticSpaceOpenRestriction

/-! Compatibility of the pulled germ with shrinking either side of a chart. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Forster
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer AnalyticSheaf Stein AnalyticSpace ComplexStalk LocalRank StalkModule
variable {X Y : AnalyticSpace} {M : SheafOfModules.{0} X.R} {n d : ℕ} {x : X}
variable {U Q : Opens X} {V W : Opens Y} {I : Type} [Fintype I]

namespace Direct

theorem congr_open {p q : PointData x Y} (e : p = q)
    (h : p.target ∈ V) (k : q.target ∈ V) (a : Coeff Y.R V) :
    p.hom (StalkRing.germ Y.R h a) = q.hom (StalkRing.germ Y.R k a) := by
  subst q
  rfl

theorem sub (j : OpenPart.space U ⟶ Y) (i : Q ≤ U) (p : Q)
    (h : (OpenPart.restrict i ≫ j).base p ∈ V)
    (k : j.base (⟨p.val,i p.property⟩ : U) ∈ V) (a : Coeff Y.R V) :
    back (OpenPart.restrict i ≫ j) p (StalkRing.germ Y.R h a) =
      back j ⟨p.val,i p.property⟩ (StalkRing.germ Y.R k a) :=
  congr_open (OpenPart.restrict_data i j p) h k a

theorem target (V : Opens Y) (W : Opens V) (z : V) (k : z ∈ W)
    (a : Coeff Y.R (Open.up V W)) :
    (OpenPart.inclusion V).stalkMap z
      (StalkRing.germ Y.R ((Open.up_mem V z).mpr k) a) =
      StalkRing.germ (OpenPart.space V).R k a :=
  (StalkRing.fromOpen Y.R V z).injective ((OpenPart.on_stalk V z _).trans
    (StalkRing.fromOpen_germ Y.R V z k a).symm)

theorem align {D : Opens Y} {L : Opens V} (j : OpenPart.space U ⟶ OpenPart.space V)
    (l : D ≤ Open.up V L) (i : Q ≤ U) (p : Q)
    (h : (OpenPart.restrict i ≫ j ≫ OpenPart.inclusion V).base p ∈ D)
    (k : j.base (⟨p.val,i p.property⟩ : U) ∈ L)
    (a : Coeff Y.R (Open.up V L)) :
    back (OpenPart.restrict i ≫ j ≫ OpenPart.inclusion V) p
        (StalkRing.germ Y.R h (ρ Y.R l a)) =
      back j ⟨p.val,i p.property⟩ (StalkRing.germ (OpenPart.space V).R k a) := by
  let q : U := ⟨p.val,i p.property⟩
  rw [StalkRing.restrict]
  refine (sub (j ≫ OpenPart.inclusion V) i p _ ((Open.up_mem V (j.base q)).mpr k) a).trans ?_
  rw [← target V L (j.base q) k a]
  exact congrArg (StalkRing.fromOpen X.R U q)
    (at_comp j (OpenPart.inclusion V) q rfl rfl rfl _)

end Direct
end Oka.Grauert.Forster
