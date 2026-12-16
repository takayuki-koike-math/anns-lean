module

public import Oka.AmbientBanach
public import Oka.CartanFunctions
public import Oka.SteinDimension

/-! Countably many bounded patches of controlled dimension. Every global function
admits a bounded ambient lift on each patch by the polydisc extension theorem. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Stein
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2300000
open AnalyticSheaf Transfer Cartan
variable {X : Type} [TopologicalSpace X]
variable {U W T : Opens X} {I J L : Type} {p : X}
variable {A : Functions X}
variable {d : ℕ} {K B : Set X}


open Metric

theorem Functions.Coordinates.restrict [Fintype I] {s : I → A.Global}
    (h : A.Coordinates s U) (i : W ≤ U) : A.Coordinates s W where
  inj := h.inj.mono i
  inverse x hx B hb := (h.inverse x (i hx) B hb).mono
    (fun _ hz y hy => hz y (i hy))
  image _ j := h.image _ (j.trans i)
  repr x hx := h.repr x (i hx)

structure Patch (A : Functions X) (d : ℕ) where
  I : Type
  finite : Fintype I
  bound : Fintype.card I ≤ d
  s : I → A.Global
  U : Opens X
  chart : A.Coordinates s U
  G : Opens (I → ℂ)
  compact : IsCompact (closure (G : Set (I → ℂ)))
  inside : ∀ x ∈ U, A.tuple s x ∈ G
  lift : ∀ a : A.Global, ∃ g : BoundedHolomorphic G, ∀ x ∈ U,
    g.function (A.tuple s x) = A.val a x

theorem Functions.Coordinates.extension [Fintype I] {s : I → A.Global}
    (h : A.Coordinates s U) {c : I → ℂ} {r : ℝ}
    (hd : ∀ z ∈ polydisc c (fun _ => r),
      Second.AnalyticSetAt (A.tuple s '' (U : Set X)) z) (b : A.Global) :
    ∃ f : (I → ℂ) → ℂ, AnalyticOnNhd ℂ f (polydisc c (fun _ => r)) ∧
      ∀ x ∈ U, A.tuple s x ∈ polydisc c (fun _ => r) → f (A.tuple s x) = A.val b x := by
  let D := polydisc c (fun _ => r)
  let Z := (A.tuple s '' (U : Set X)) ∩ (D : Set (I → ℂ))
  let f := fun z : I → ℂ => if h : z ∈ A.tuple s '' (U : Set X) then A.val b h.choose else 0
  have hf (x) (hx : x ∈ U) : f (A.tuple s x) = A.val b x := by
    have hx' : A.tuple s x ∈ A.tuple s '' (U : Set X) := ⟨x,hx,rfl⟩
    rw [show f (A.tuple s x) = A.val b hx'.choose from dite_eq_left hx']
    rw [h.inj hx'.choose_spec.1 hx hx'.choose_spec.2]
  have ha (z) (hz : z ∈ D) : Second.AnalyticSetAt Z z := by
    obtain ⟨n,g,hg,he⟩ := hd _ hz
    refine ⟨n,g,hg,?_⟩
    filter_upwards [he,D.isOpen.mem_nhds hz] with w hw hw'
    exact ⟨fun t => hw.mp t.1,fun t => ⟨hw.mpr t,hw'⟩⟩
  have hl : LocalRestriction Z f := by
    rintro _ ⟨⟨x,hx,rfl⟩,_⟩
    obtain ⟨g,hg,he⟩ := h.repr x hx ⊤ trivial b
    refine ⟨g,hg,?_⟩
    filter_upwards [h.inverse x hx _ he] with z hz hZ
    obtain ⟨y,hy,rfl⟩ := hZ.1
    exact (hz y hy rfl trivial).symm.trans (hf y hy).symm
  obtain ⟨g,hg,he⟩ := polydisc_extension_of_germs (S := Z) (fun _ hz => hz.2) ha hl
  exact ⟨g,hg,fun x hx h' => (he ⟨⟨_,hx,rfl⟩,h'⟩).trans (hf x hx)⟩

theorem patch_at (D : LocalDimensionLE A d) (p : X) : ∃ P : Patch A d, p ∈ P.U := by
  obtain ⟨I,fi,s,U,hp,h,hi⟩ := D p
  let c := A.tuple s p
  obtain ⟨n,g,hg,he⟩ := h.image U le_rfl p hp
  obtain ⟨r,hr,hb⟩ := Metric.mem_nhds_iff.mp
    (he.eventually_nhds.and (eventually_all.mpr fun i => (hg i).eventually_analyticAt))
  have ha (z) (hz : z ∈ polydisc c (fun _ => r)) :
      Second.AnalyticSetAt (A.tuple s '' (U : Set X)) z := by
    have hy := hb (mem_ball.mpr ((dist_pi_lt_iff hr).mpr hz))
    exact ⟨n,g,hy.2,hy.1⟩
  let G : Opens (I → ℂ) := ⟨ball c (r/2),isOpen_ball⟩
  let W : Opens X := ⟨(U : Set X) ∩ A.tuple s ⁻¹' G,U.isOpen.inter
    (G.isOpen.preimage (A.tuple_cont s))⟩
  have hc : IsCompact (closure (G : Set (I → ℂ))) :=
    (isCompact_closedBall c (r/2)).of_isClosed_subset isClosed_closure closure_ball_subset_closedBall
  have hsub : closure (G : Set (I → ℂ)) ⊆ polydisc c (fun _ => r) := by
    intro z hz
    exact (dist_pi_lt_iff hr).mp ((mem_closedBall.mp (closure_ball_subset_closedBall hz)).trans_lt
      (half_lt_self hr))
  have hs : (G : Set (I → ℂ)) ⊆ closure (G : Set (I → ℂ)) := subset_closure
  refine ⟨⟨I,fi,hi,s,W,h.restrict (fun _ hx => hx.1),G,hc,fun _ hx => hx.2,?_⟩,
    hp,mem_ball_self (half_pos hr)⟩
  intro a
  obtain ⟨f,hf,hf'⟩ := h.extension ha a
  obtain ⟨b,hb⟩ := hc.bddAbove_image (hf.mono hsub).continuousOn.norm
  let k := fun z (hz : z ∈ G) => hb ⟨z,hs hz,rfl⟩
  exact ⟨BoundedHolomorphic.ofFun f (hf.mono (hs.trans hsub)) b k,
    fun x hx => (BoundedHolomorphic.ofFun_apply _ _ _ _ hx.2).trans (hf' _ hx.1 (hsub (hs hx.2)))⟩

namespace Patch
variable (P : Patch A d)
instance : Fintype P.I := P.finite
abbrev V := P.I → ℂ
abbrev f := A.tuple P.s
abbrev Hinf := BoundedHolomorphic P.G
def z (x : X) (hx : x ∈ P.U) : P.G := ⟨P.f x,P.inside x hx⟩

theorem axis (k : P.I) : ∃ a : P.Hinf, ∀ z ∈ P.G, a.function z = z k := by
  let f := (ContinuousLinearMap.proj k : P.V →L[ℂ] ℂ)
  obtain ⟨c,hc⟩ := P.compact.bddAbove_image f.continuous.norm.continuousOn
  let t := fun z (hz : z ∈ P.G) => hc ⟨z,subset_closure hz,rfl⟩
  exact ⟨BoundedHolomorphic.ofFun f (fun z _ => f.analyticAt z) c t,
    fun _ hz => BoundedHolomorphic.ofFun_apply _ _ _ _ hz⟩
end Patch

structure Cover (A : Functions X) (d : ℕ) where
  T : Type
  countable : Countable T
  P : T → Patch A d
  cover : ∀ x, ∃ i, x ∈ (P i).U

theorem LocalDimensionLE.cover [SigmaCompactSpace X] (D : LocalDimensionLE A d) :
    Nonempty (Cover A d) := by
  choose P hp using patch_at D
  obtain ⟨t,ht,he⟩ := countable_cover_nhds_of_sigmaCompact
    (f := fun x => ((P x).U : Set X)) (fun x => (P x).U.isOpen.mem_nhds (hp x))
  refine ⟨⟨t,ht.to_subtype,fun i => P i.val,fun x => ?_⟩⟩
  obtain ⟨i,hi,hx⟩ := mem_iUnion₂.mp (show x ∈ ⋃ i ∈ t, ((P i).U : Set X) by
    rw [he]; trivial)
  exact ⟨⟨i,hi⟩,hx⟩

end Oka.Stein
