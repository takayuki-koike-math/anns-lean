module

public import Oka.AnalyticRingStalk
public import Oka.OpenRestriction

/-! The ring stalk is unchanged by passage to an open neighbourhood, with formulas on all local sections. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.StalkRing
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Stein Transfer AnalyticSheaf
variable {Y : Type} [TopologicalSpace Y] {B : Functions Y}
variable {S : TopCat.Sheaf RingCat.{0} (TopCat.of Y)}
variable {U V W : Opens Y} {p : Y}
variable (D : Thickening S B)


open Stein.Open
variable (S) (U) (x : U)

theorem open_model :
    ∃ e : stalk (Open.ring U S) x ≃+* stalk S x.val,
      ∀ (V : Opens U) (h : x ∈ V) (s : Coeff S (up U V)),
        e (germ (Open.ring U S) h s) = germ S ((up_mem U x).mpr h) s := by
  apply StalkModel.equiv (presheaf (Open.ring U S)) x
    (fun V h s => germ S ((up_mem U x).mpr h) s)
  · intro V W i hv s
    exact restrict S (up_mono U i.le) ((up_mem U x).mpr hv) _
  · intro V hv s t he
    obtain ⟨W,hw,i,j,eq⟩ := common he
    refine ⟨down U W,hw,homOfLE (Open.lift U i),?_⟩
    have hh := congrArg (ρ S (Open.cut U W)) eq
    rw [Transfer.rr,Transfer.rr] at hh
    exact hh
  · intro b
    obtain ⟨V,i,hv,s,rfl⟩ := repr b x.property
    exact ⟨down U V,hv,ρ S (Open.cut U V) s,restrict S _ _ _⟩
  · intro V h a b
    exact map_add (germ S ((up_mem U x).mpr h)) _ _
  · intro V h a b
    exact map_mul (germ S ((up_mem U x).mpr h)) _ _

def fromOpen : stalk (Open.ring U S) x ≃+* stalk S x.val := (open_model S U x).choose

theorem fromOpen_germ {V : Opens U} (h : x ∈ V) (s : Coeff S (up U V)) :
    fromOpen S U x (germ (Open.ring U S) h s) = germ S ((up_mem U x).mpr h) s :=
  (open_model S U x).choose_spec V h s

theorem fromOpen_global (s : Coeff S U) :
    fromOpen S U x (global (Open.ring U S) x (ρ S (up_le U) s)) =
      germ S x.property s := by
  rw [global,fromOpen_germ,restrict]
end Oka.Grauert.StalkRing
