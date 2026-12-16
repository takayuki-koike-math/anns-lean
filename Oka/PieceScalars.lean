module

public import Oka.PieceEmbedding
public import Oka.CartanFinite

/-! Ambient holomorphic representatives on the embedded polyhedron and the induced map of rings. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Stein.Piece
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2300000
open AnalyticSheaf Transfer Cartan
variable {X : Type} [TopologicalSpace X]
variable {U W T : Opens X} {I J L : Type} {p : X}
variable {A : Functions X}
variable (P : Piece A) {Y Z : Opens P.D}


open Cartan.Sec

def atY {Y : Opens P.D} (x : P.dom Y) : Y :=
  ⟨⟨P.f x,((P.mem Y).mp x.property).1.2⟩,
    mem_region.mp ((P.mem Y).mp x.property).2⟩

/-- Local lifting to the ambient polydisc at a point, also valid off the image. -/
theorem lift_scalar (c : Coeff A.R (P.dom Y)) {z : P.V} (hz : z ∈ region Y) :
    ∃ g : P.V → ℂ, AnalyticAt ℂ g z ∧
      ∀ᶠ w in 𝓝 z, ∀ x : P.dom Y, P.f x = w → A.ev x c = g w := by
  by_cases h : z ∈ P.Zset
  · obtain ⟨p,hp,rfl⟩ := h
    obtain ⟨U,hu,hU⟩ := P.cover _ hp
    obtain ⟨g,hg,he⟩ := hU.repr _ hu _ ((P.mem Y).mpr ⟨hp,hz⟩) c
    have hh := P.near (region_sub _ hz) (C := fun x =>
        ∀ hx : x ∈ P.dom Y, A.ev ⟨x,hx⟩ c = g (P.f x)) (by
      intro x hx hxp
      rw [P.inj hx hp hxp]
      exact he)
    refine ⟨g,hg,?_⟩
    filter_upwards [hh] with w hw x hx
    exact (hw _ ((P.mem Y).mp x.property).1 hx x.property).trans (congrArg g hx)
  · have hh := P.near (region_sub _ hz) (C := fun _ => False)
      (fun x hx he => (h ⟨x,hx,he⟩).elim)
    refine ⟨fun _ => 0,analyticAt_const,?_⟩
    filter_upwards [hh] with w hw x hx
    exact (hw _ ((P.mem Y).mp x.property).1 hx).elim

def representative (c : Coeff A.R (P.dom Y)) (z : P.V) : ℂ :=
  if h : ∃ x : P.dom Y, P.f x = z then A.ev h.choose c else 0

theorem rep_eq (c : Coeff A.R (P.dom Y)) (x : P.dom Y) :
    P.representative c (P.f x) = A.ev x c := by
  have h : ∃ y : P.dom Y, P.f y = P.f x := ⟨x,rfl⟩
  rw [representative,dite_eq_left h]
  have he : h.choose = x := Subtype.ext
    (P.inj (P.dom_le _ h.choose.property) (P.dom_le _ x.property) h.choose_spec)
  rw [he]

theorem rep_regular (c : Coeff A.R (P.dom Y)) {z : P.V} (hz : z ∈ region Y) :
    ∃ g, AnalyticAt ℂ g z ∧ ∀ᶠ w in 𝓝 z, w ∈ P.Zset → P.representative c w = g w := by
  obtain ⟨g,hg,he⟩ := P.lift_scalar c hz
  refine ⟨g,hg,?_⟩
  filter_upwards [he,(region_open Y).mem_nhds hz] with w hw hy h
  obtain ⟨x,hx,rfl⟩ := h
  let y : P.dom Y := ⟨x,(P.mem Y).mpr ⟨hx,hy⟩⟩
  exact (P.rep_eq c y).trans (hw y rfl)

variable (H : IsStein A)

include H in
theorem pull_exists (Y : Opens P.D) (a : RingOn Y) :
    ∃ b : Coeff A.R (P.dom Y), ∀ x : P.dom Y, A.ev x b = eval (P.atY x) a := by
  obtain ⟨b,hb⟩ := H.calculus P.s (P.dom Y) (fn a)
    (fun x hx => analytic_fn _ _ ((P.mem _).mp hx).2)
  exact ⟨b,fun x => (hb x).trans (functionOfSection_value P.D Y a (P.atY x))⟩

def pull (Y : Opens P.D) : RingOn Y →+* Coeff A.R (P.dom Y) where
  toFun a := (P.pull_exists H Y a).choose
  map_one' := A.ext fun x => by rw [(P.pull_exists H Y _).choose_spec,map_one,map_one]
  map_zero' := A.ext fun x => by rw [(P.pull_exists H Y _).choose_spec,map_zero,map_zero]
  map_add' a b := A.ext fun x => by
    rw [(P.pull_exists H Y _).choose_spec,map_add,map_add,
      (P.pull_exists H Y a).choose_spec,(P.pull_exists H Y b).choose_spec]
  map_mul' a b := A.ext fun x => by
    rw [(P.pull_exists H Y _).choose_spec,map_mul,map_mul,
      (P.pull_exists H Y a).choose_spec,(P.pull_exists H Y b).choose_spec]

theorem ev_pull (a : RingOn Y) (x : P.dom Y) :
    A.ev x (P.pull H Y a) = eval (P.atY x) a := (P.pull_exists H Y a).choose_spec x

abbrev source := Open.ring P.outer A.R
abbrev baseRing := structureSheaf (E := P.V) P.D

def scalarMap : P.baseRing ⟶ ((Opens.map P.map).sheafPushforwardContinuous RingCat
    (Opens.grothendieckTopology P.D) (Opens.grothendieckTopology P.outer)).obj P.source where
  hom := {
    app := fun Y => RingCat.ofHom (P.pull H Y.unop)
    naturality := by
      intro Y Z i
      ext a
      change P.pull H Z.unop (res i.unop.le a) =
        ρ A.R (P.dom_mono i.unop.le) (P.pull H Y.unop a)
      apply A.ext
      intro x
      rw [ev_pull,A.res,ev_pull,eval_res]
      rfl }

abbrev pushed (M : SheafOfModules.{0} A.R) : Cartan.Sec.Mod P.D :=
  push (P.scalarMap H) (Open.restrict P.outer M)

abbrev upstairs (M : SheafOfModules.{0} A.R) (Y : Opens P.D) :
    Transfer.Sec (P.pushed H M) Y ≃+ Transfer.Sec M (P.dom Y) := AddEquiv.refl _

theorem up_rst (M : SheafOfModules.{0} A.R) (i : Y ≤ Z) (c : Transfer.Sec (P.pushed H M) Z) :
    P.upstairs H M Y (rst _ i c) = rst M (P.dom_mono i) (P.upstairs H M Z c) := rfl

theorem up_scale (M : SheafOfModules.{0} A.R) (a : RingOn Y) (c : Transfer.Sec (P.pushed H M) Y) :
    P.upstairs H M Y (a • c) = P.pull H Y a • P.upstairs H M Y c := rfl

end Oka.Stein.Piece
