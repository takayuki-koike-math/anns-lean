module

public import Oka.CompatibleLifts

/-! Differences and directional derivatives on the ambient patches are linear
tests on the same completely metrizable space of compatible lifts. -/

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
variable {d : ℕ}

namespace Cover
variable (C : Cover A d)


variable (i j : C.T)

def pairTest : Test C.B ((C.P i).V × (C.P j).V) ((C.P i).G ×ˢ (C.P j).G) where
  eval a z := (a.val i).function z.1 - (a.val j).function z.2
  cont a z hz := by
    let h := ((C.continuous_entry i).comp (continuous_fst (Y := (C.P i).V × (C.P j).V))).prodMk
      (continuous_fst.comp continuous_snd)
    let g := ((C.continuous_entry j).comp (continuous_fst (Y := (C.P i).V × (C.P j).V))).prodMk
      (continuous_snd.comp continuous_snd)
    have hi := ((a.val i).at_point hz.1).comp (x := (a,z)) h.continuousAt
    have hj := ((a.val j).at_point hz.2).comp (x := (a,z)) g.continuousAt
    exact hi.sub hj
  diff a z hz :=
    (((a.val i).analytic _ hz.1).differentiableAt.comp _ differentiableAt_fst).sub
      (((a.val j).analytic _ hz.2).differentiableAt.comp _ differentiableAt_snd)
  perturb a b c z hz := by
    change ((a.val i + c • b.val i).function z.1 -
      (a.val j + c • b.val j).function z.2) = _
    rw [BoundedHolomorphic.perturb _ _ c hz.1,BoundedHolomorphic.perturb _ _ c hz.2]
    ring

def tangentTest : Test C.B ((C.P i).V × (C.P i).V)
    ((C.P i).G ×ˢ (univ : Set (C.P i).V)) where
  eval a z := fderiv ℂ (a.val i).function z.1 z.2
  cont a z hz := by
    let h := ((C.continuous_entry i).comp (continuous_fst (Y := (C.P i).V × (C.P i).V))).prodMk
      (continuous_fst.comp continuous_snd)
    have hi := ((a.val i).derivative hz.1).comp (x := (a,z)) h.continuousAt
    exact hi.clm_apply (continuous_snd.comp continuous_snd).continuousAt
  diff a z hz :=
    (((a.val i).analytic _ hz.1).fderiv.differentiableAt.comp _ differentiableAt_fst).clm_apply
      differentiableAt_snd
  perturb a b c z hz := by
    change fderiv ℂ (a.val i + c • b.val i).function z.1 z.2 = _
    rw [BoundedHolomorphic.perturb_deriv _ _ c hz.1]
    rfl

theorem detects_pairs (H : IsStein A) {x y : X}
    (hx : x ∈ (C.P i).U) (hy : y ∈ (C.P j).U) (hne : x ≠ y) :
    ∃ a, (C.pairTest i j).eval a ((C.P i).f x,(C.P j).f y) ≠ 0 := by
  obtain ⟨s,hs⟩ := H.separate _ _ hne
  obtain ⟨a,ha⟩ := C.lift s
  exact ⟨a,sub_ne_zero.mpr (fun he => hs ((ha i _ hx).symm.trans (he.trans (ha j _ hy))))⟩

theorem detects_tangent {z v : (C.P i).V} (hz : z ∈ (C.P i).G) (hv : v ≠ 0) :
    ∃ a, (C.tangentTest i).eval a (z,v) ≠ 0 := by
  obtain ⟨k,hk⟩ : ∃ k, v k ≠ 0 := by
    by_contra! h
    exact hv (funext h)
  obtain ⟨a,ha⟩ := C.axis i k
  let L := (ContinuousLinearMap.proj k : (C.P i).V →L[ℂ] ℂ)
  have he : (a.val i).function =ᶠ[𝓝 z] L := by
    filter_upwards [(C.P i).G.isOpen.mem_nhds hz] with y hy using ha y hy
  refine ⟨a,?_⟩
  change fderiv ℂ (a.val i).function z v ≠ 0
  rw [he.fderiv_eq,L.fderiv]
  exact hk


open Module

variable [Fintype J]

theorem enough (hj : 2*d < Fintype.card J) :
    finrank ℝ ((C.P i).V × (C.P j).V) < 2 * Fintype.card J := by
  rw [finrank_prod,complex_card,complex_card]
  have hi := (C.P i).bound
  have hj' := (C.P j).bound
  omega

/-- One simultaneous choice for all patches, pairs and nonzero tangents. -/
theorem selection (H : IsStein A) (hj : 2*d < Fintype.card J) :
    ∃ a : J → C.B,
      (∀ i j (x y : X), x ∈ (C.P i).U → y ∈ (C.P j).U → x ≠ y →
        ∃ k, ((a k).val i).function ((C.P i).f x) ≠ ((a k).val j).function ((C.P j).f y)) ∧
      ∀ i (z v : (C.P i).V), z ∈ (C.P i).G → v ≠ 0 →
        ∃ k, fderiv ℂ ((a k).val i).function z v ≠ 0 := by
  have hp (i j : C.T) := (C.pairTest i j).generic
    ((C.P i).G.isOpen.prod (C.P j).G.isOpen) (C.enough i j hj)
  have ht (i : C.T) := (C.tangentTest i).generic
    ((C.P i).G.isOpen.prod isOpen_univ) (C.enough i i hj)
  have h := (eventually_countable_forall.mpr (fun i => eventually_countable_forall.mpr (hp i))).and
    (eventually_countable_forall.mpr ht)
  obtain ⟨a,ha,ha'⟩ := (dense_of_mem_residual h).nonempty
  refine ⟨a,?_,?_⟩
  · intro i j x y hx hy hn
    obtain ⟨k,hk⟩ := ha i j _ ⟨(C.P i).inside _ hx,(C.P j).inside _ hy⟩
      (C.detects_pairs i j H hx hy hn)
    exact ⟨k,sub_ne_zero.mp hk⟩
  · exact fun i z v hz hv => ha' i (z,v) ⟨hz,trivial⟩ (C.detects_tangent i hz hv)

theorem immersion (H : IsStein A) (hj : 2*d < Fintype.card J) :
    ∃ s : J → A.Global, Function.Injective (A.tuple s) ∧
      ∀ i : C.T, ∃ g : (C.P i).V → (J → ℂ), AnalyticOnNhd ℂ g (C.P i).G ∧
        (∀ z ∈ (C.P i).G, Function.Injective (fderiv ℂ g z)) ∧
        ∀ x ∈ (C.P i).U, g ((C.P i).f x) = A.tuple s x := by
  obtain ⟨a,ha,hv⟩ := C.selection H hj
  choose s hs using fun k => C.realize H (a k)
  refine ⟨s,?_,?_⟩
  · intro x y he
    by_contra hn
    obtain ⟨i,hi⟩ := C.cover x
    obtain ⟨j,hj'⟩ := C.cover y
    obtain ⟨k,hk⟩ := ha i j x y hi hj' hn
    exact hk ((hs k i x hi).trans ((congrFun he k).trans (hs k j y hj').symm))
  · intro i
    let f := fun k => ((a k).val i).function
    have hf (k) : AnalyticOnNhd ℂ (f k) (C.P i).G := ((a k).val i).analytic
    refine ⟨fun z k => f k z,fun z hz => AnalyticAt.pi (fun k => hf k z hz),?_,
      fun x hx => funext (fun k => hs k i x hx)⟩
    intro z hz v w he
    by_contra hn
    obtain ⟨k,hk⟩ := hv i z (v-w) hz (sub_ne_zero.mpr hn)
    apply hk
    change fderiv ℂ (f k) z (v-w) = 0
    rw [map_sub,sub_eq_zero]
    rw [fderiv_pi (fun k => (hf k z hz).differentiableAt)] at he
    exact congrFun he k

end Cover

end Oka.Stein
