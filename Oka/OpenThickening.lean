module

public import Oka.ThickMap
public import Oka.OpenAtlas

/-! Restriction to an open subspace preserves all four conditions on the analytic thickening. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Locality
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Stein Transfer AnalyticSheaf
variable {Y : Type} [TopologicalSpace Y] {B : Functions Y}
variable {S : TopCat.Sheaf RingCat.{0} (TopCat.of Y)}
variable {U V W : Opens Y} {p : Y}
variable (D : Thickening S B)
open Stein.Open
variable (U : Opens Y)


def openReduction : Open.ring U S ⟶ (onOpen B U).R where
  hom := {
    app V := D.π.hom.app (op (up U V.unop))
    naturality := by
      intro V W i
      ext t
      exact D.map_res (up_mono U i.unop.le) t }

theorem open_kills {n : ℕ} {V : Opens U} {a : Coeff S (up U V)}
    (h : Kills D.π n a) :
    Kills (openReduction D U) n (U := V) a := by
  induction n generalizing V with
  | zero => exact h
  | succ n ih =>
    intro W i t ht
    exact ih (V := W) (h (up U W) (up_mono U i) t ht)

def openThick : Thickening (Open.ring U S) (onOpen B U) where
  π := openReduction D U
  comm := fun {V} a b => D.comm (U := up U V) a b
  onto := by
    intro V a x hx
    obtain ⟨W,i,hw,t,ht⟩ := D.onto (U := up U V) a x.val ((up_mem U x).mpr hx)
    refine ⟨down U W,Open.lift U i,hw,ρ S (Open.cut U W) t,?_⟩
    change D.map W t = _ at ht
    exact (D.map_res (Open.cut U W) t).trans
      ((congrArg (ρ B.R (Open.cut U W)) ht).trans (Transfer.rr _ _ _))
  finite := by
    intro x
    obtain ⟨V,hv,J,fJ,a,ha,h⟩ := D.finite x.val
    let k := Open.cut U V
    refine ⟨down U V,hv,J,fJ,fun j => ρ S k (a j),?_,?_⟩
    · intro j
      exact (D.map_res k _).trans ((congrArg (ρ B.R k) (ha j)).trans (map_zero _))
    intro W i b hb y hy
    obtain ⟨P,l,hp,c,hc⟩ := h ((up_mono U i).trans k) b hb y.val ((up_mem U y).mpr hy)
    let m := Open.cut U P
    refine ⟨down U P,Open.lift U l,hp,fun j => ρ S m (c j),?_⟩
    have e := congrArg (ρ S m) hc
    change (∑ j, ρ S m (c j) * ρ S (up_mono U ((Open.lift U l).trans i)) (ρ S k (a j))) =
      ρ S (up_mono U (Open.lift U l)) b
    simpa only [map_sum,map_mul,Transfer.rr] using e
  nil := by
    intro x
    obtain ⟨V,hv,n,hn⟩ := D.nil x.val
    have e := D.kills_res hn (Open.cut U V)
    rw [map_one] at e
    exact ⟨down U V,hv,n,open_kills D U (V := down U V) e⟩
end Oka.Grauert.Locality
