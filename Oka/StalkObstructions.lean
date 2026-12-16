module

public import Oka.CechTermExact
public import Oka.TwoObstructions

/-! Control the reduction of the higher direct image itself, allowing the coefficient module to have torsion. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.AtPoint
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Stein AnalyticSheaf Transfer
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {A : Functions X} {B : Functions Y}
variable {f : TopCat.of X ⟶ TopCat.of Y} {p : Y} {V W U : Opens Y}
variable {R : TopCat.Sheaf RingCat.{0} (TopCat.of X)}
variable {S : TopCat.Sheaf RingCat.{0} (TopCat.of Y)}
open Cech SiteSections
variable {M N L : SheafOfModules.{0} A.R}
variable (g : Map A B f) (C : PairCover A f p) {n q : ℕ}
variable [T2Space X] [LocallyCompactSpace X] [SecondCountableTopology X] [T2Space Y]
variable (b : Atlas B) (h : Coherent A.R M) (a : M ⟶ M)
variable {P Q T : SheafOfModules.{0} B.R}
abbrev Calc (M : SheafOfModules.{0} A.R) (q : ℕ) (P : SheafOfModules.{0} B.R) :=
  Model ((complex g C M).d q) ((complex g C M).d (q+1)) P C.base


include b h in
theorem remove_boundary (w : Tm g C (cokernel a) q) :
    ∃ u, send g C (cokernel.π a) (q+1) (diff g C M q u) =
      diff g C (cokernel a) q w := by
  cases q with
  | zero => exact ⟨0,by rw [map_zero,map_zero,diff_zero]⟩
  | succ n =>
    obtain ⟨u,hu⟩ := send_onto g C b (cokernel.π a) h (cokernel_coherent a h.1 h) n w
    exact ⟨u,by rw [← commute,hu]⟩

include b h in
theorem obstruction_one (E : Calc g C M q P) (F : Calc g C (cokernel a) q Q)
    (x : Cy g C M (q+1))
    (hx : classes F C.mem (cycleMap g C (cokernel.π a) _ x) = 0) :
    ∃ (y : Cy g C M (q+1)) (w : Tm g C M (q+1)) (t : Cy g C (kernel a) (q+2)),
      classes E C.mem y = classes E C.mem x ∧ y.val = send g C a _ w ∧
      diff g C M _ w = send g C (kernel.ι a) _ t.val := by
  obtain ⟨r,hr⟩ := (classes_zero F C.mem _).mp hx
  obtain ⟨s,hs⟩ := remove_boundary g C b h a r
  have e : send g C (cokernel.π a) _ (diff g C M q s) =
      send g C (cokernel.π a) _ x.val := hs.trans hr
  let v : Cy g C M (q+1) := ⟨diff g C M q s,square g C s⟩
  have hv : classes E C.mem v = 0 := (classes_zero E C.mem _).mpr ⟨s,rfl⟩
  let y := x - v
  have hy : send g C (cokernel.π a) _ y.val = 0 := by
    change send g C _ _ (x.val - diff g C M q s) = 0
    rw [map_sub,e,sub_self]
  obtain ⟨w,hw⟩ := send_exact g C b a h h _ hy
  have ha : send g C a _ (diff g C M (q+1) w) = 0 := by
    rw [← commute,hw]
    exact y.property
  obtain ⟨t,ht⟩ := send_kernel g C a _ ha
  have he : diff g C (kernel a) (q+2) t = 0 := by
    apply send_mono g C (kernel.ι a) _
    rw [map_zero,← commute,ht,square]
  exact ⟨y,w,⟨t,he⟩,by rw [show y = x-v from rfl,map_sub,hv,sub_zero],hw.symm,ht.symm⟩

omit [T2Space X] [LocallyCompactSpace X] [SecondCountableTopology X] [T2Space Y] in
theorem obstruction_two (D : Calc g C (kernel a) (q+1) T)
    (y : Cy g C M (q+1)) (w : Tm g C M (q+1)) (t : Cy g C (kernel a) (q+2))
    (hy : y.val = send g C a _ w) (hw : diff g C M _ w = send g C (kernel.ι a) _ t.val)
    (ht : classes D C.mem t = 0) :
    ∃ x : Cy g C M (q+1), send g C a _ x.val = y.val := by
  obtain ⟨r,hr⟩ := (classes_zero D C.mem _).mp ht
  change diff g C (kernel a) (q+1) r = t.val at hr
  refine ⟨⟨w - send g C (kernel.ι a) (q+1) r,?_⟩,?_⟩
  · change diff g C M (q+1) (_-_) = 0
    rw [map_sub,commute,hr,hw,sub_self]
  · change send g C a (q+1) (_-_) = _
    rw [map_sub,send_zero g C (kernel.condition a),sub_zero,hy]


include b h in
theorem reduce_finite [IsNoetherianRing (K B)] {L : SheafOfModules.{0} B.R}
    (z : B.Global)
    (E : Calc g C M q P)
    (F : Calc g C (cokernel (Cuts.multiply M (scalar g z))) q Q)
    (D : Calc g C (kernel (Cuts.multiply M (scalar g z))) (q+1) T)
    (hq : Small Q p) (ht : Small T p)
    (e : P ⟶ L) [Epi e] (he : Cuts.multiply P z ≫ e = 0) : Small L p := by
  let u := Cuts.multiply M (scalar g z)
  let f := (morph p e).comp (classes E C.mem)
  let v := (classes F C.mem).comp (cycleMap g C (cokernel.π u) (q+1))
  apply finite_obstructions f v (LinearMap.ker (diff g C M (q+1))).subtype
    (send g C u (q+1)) (diff g C M (q+1))
    ((send g C (kernel.ι u) (q+2)).comp (LinearMap.ker (diff g C (kernel u) (q+2))).subtype)
    (classes D C.mem) ((onto p e).comp (classes_onto E C.mem)) hq ht
  · intro x hx
    obtain ⟨y,w,t,ey,hw,et⟩ := obstruction_one g C b h u E F x hx
    exact ⟨y,w,t,congrArg (morph p e) ey,hw,et⟩
  · intro y w t hy hw hh
    obtain ⟨x,hx⟩ := obstruction_two g C u D y w t hy hw hh
    have h' : morph p (Cuts.multiply (Term g C M (q+1)) z) x.val = y.val := by
      rw [← scalar_send]
      exact hx
    change morph p e (classes E C.mem y) = 0
    rw [← classes_scalar E C.mem z x y h']
    exact zero_morph he _

end Oka.Grauert.AtPoint
