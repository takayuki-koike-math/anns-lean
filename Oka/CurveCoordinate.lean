module

public import Oka.GrauertEmbedded
public import Oka.ParameterSupport
public import Oka.GlobalConstants

/-! Complex curve charts with a global coordinate. The point parameter and its basic properties. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Curve
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer AnalyticSheaf Stein Stein.Thickening
variable {Y : Type} [TopologicalSpace Y] {B : Functions Y}
variable {U V W Z : Opens Y} {p : Y} {I J L : Type}
variable {N M : SheafOfModules.{0} B.R}


/-- The coordinate may take values in any open subset of the complex line. -/
structure Coordinate (B : Functions Y) where
  t : Y → ℂ
  model : Presentation B t
  openMap : IsOpenMap t

namespace Coordinate
variable (c : Coordinate B)

theorem embedding : Topology.IsOpenEmbedding c.t :=
  ⟨c.model.embedding,c.openMap.isOpen_range⟩

include c in
theorem atlas : Atlas B := by
  let _ := c.embedding.locallyCompactSpace
  exact (embeddings c.model).atlas

def parameter (p : Y) : B.Global :=
  (c.model.pull ⊤ (fun z => z - c.t p) (fun _ _ => analyticAt_id.sub analyticAt_const)).choose

theorem value (p y : Y) : B.val (c.parameter p) y = c.t y - c.t p :=
  (c.model.pull ⊤ (fun z => z - c.t p)
    (fun _ _ => analyticAt_id.sub analyticAt_const)).choose_spec ⟨y,trivial⟩

theorem eval (p : Y) (x : U) :
    B.ev x (ρ B.R le_top (c.parameter p)) = c.t x - c.t p := by
  rw [B.res]
  exact c.value p x

theorem value_zero (p : Y) : B.val (c.parameter p) p = 0 := by rw [c.value,sub_self]

theorem only (p : Y) : Parameter.ZeroOnlyAt (unthick B) (c.parameter p) p := by
  intro y hy
  change B.val (c.parameter p) y = 0 at hy
  rw [c.value] at hy
  exact c.model.embedding.injective (sub_eq_zero.mp hy)

include c in
theorem other (hp : p ∈ U) : ∃ y ∈ U, y ≠ p := by
  have h : c.t '' (U : Set Y) ∈ 𝓝 (c.t p) := (c.openMap _ U.isOpen).mem_nhds ⟨p,hp,rfl⟩
  obtain ⟨_,⟨y,hy,rfl⟩,hne⟩ :=
    (Filter.Eventually.and (show ∀ᶠ z in 𝓝[≠] c.t p, z ∈ c.t '' (U : Set Y) from
      mem_nhdsWithin_of_mem_nhds h) self_mem_nhdsWithin).exists
  exact ⟨y,hy,fun he => hne (congrArg c.t he)⟩

end Coordinate

theorem near_nonzero {a : Coeff B.R U} (hp : p ∈ U) (h : B.ev ⟨p,hp⟩ a ≠ 0) :
    ∃ (V : Opens Y) (i : V ≤ U), p ∈ V ∧ ∀ x : V, B.ev ⟨x.val,i x.property⟩ a ≠ 0 := by
  let V : Opens U := ⟨{x | B.ev x a ≠ 0},isOpen_ne_fun (B.cont a) continuous_const⟩
  refine ⟨Open.up U V,Open.up_le U,(Open.up_mem U ⟨p,hp⟩).mpr h,?_⟩
  rintro ⟨_,x,hx,rfl⟩
  exact hx

theorem local_unit (b : Atlas B) {a : Coeff B.R U}
    (hp : p ∈ U) (h : B.ev ⟨p,hp⟩ a ≠ 0) :
    ∃ (V : Opens Y) (i : V ≤ U), p ∈ V ∧ ∃ d, d * ρ B.R i a = 1 := by
  obtain ⟨V,i,hv,hV⟩ := b p U hp
  let z : (onOpen B V).Global := ρ B.R ((Open.up_le V).trans i) a
  let x : V := ⟨p,hv⟩
  have hz : (onOpen B V).ev ⟨x,show x ∈ (⊤ : Opens V) from trivial⟩ z ≠ 0 := by
    change B.ev _ (ρ B.R ((Open.up_le V).trans i) a) ≠ 0
    rw [B.res]
    exact h
  obtain ⟨W,j,hw,d,hd⟩ := local_inverse hV (show x ∈ (⊤ : Opens V) from trivial) z hz
  refine ⟨Open.up V W,(Open.up_le V).trans i,(Open.up_mem V x).mpr hw,d,?_⟩
  change (show Coeff B.R (Open.up V W) from d) *
    ρ B.R (Open.up_mono V j) (ρ B.R ((Open.up_le V).trans i) a) = 1 at hd
  rwa [Transfer.rr] at hd

end Oka.Grauert.Curve
