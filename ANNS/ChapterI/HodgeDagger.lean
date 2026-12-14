module

public import ANNS.ChapterI.HodgeFlatPair

/-! # The formal adjoint of a first-order system with arbitrary smooth Hermitian densities

The differential operator acts on the full metric density. Its derivative terms are retained in the adjoint, but disappear from the principal symbol.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 200000
open Set Function Filter Topology MeasureTheory
open scoped ContDiff

namespace ANNS.Hodge
open EllipticLocal CoordinatePDE SmoothFields SmoothPartials

open scoped ComplexConjugate
variable {n r s q m l : ℕ} {U K : Set (Chart n)} {x : Chart n}

namespace System

variable {P : System n r s m} {Q : System n s q l} {v w : Chart n → Fiber r}


variable {D : Chart n → Block r} {H : Chart n → Block s}
    {R : System n r s 1}

def weight (D : Chart n → Block r) : System n r r 0 :=
  ⟨fun a b ↦ .coeff (fun y ↦ D y a b)⟩

def unweight (D : Chart n → Block r) : System n r r 0 :=
  ⟨fun a b ↦ .coeff (inverseEntry D a b)⟩

theorem weight_smooth (hd : FrameWeight U D) : (weight D).Smooth U := hd.smooth

theorem unweight_smooth (hU : IsOpen U) (hd : FrameWeight U D) : (unweight D).Smooth U :=
  hd.inverse_smooth hU

theorem weight_act (D : Chart n → Block r) (v : Chart n → Fiber r) (y : Chart n) :
    (weight D).act v y = packMatrix r (D y) (v y) := rfl

theorem weight_principal (D : Chart n → Block r) (v : Fiber r) (y ξ : Chart n) :
    (weight D).principal y ξ v = packMatrix r (D y) v := rfl

theorem weight_unweight (hd : FrameWeight U D) (hy : x ∈ U) (u : Fiber r) :
    packMatrix r (D x) (fun a ↦ ∑ b,inverseEntry D a b x * u b) = u := by
  have hsur := LinearMap.surjective_of_injective (f := (packMatrix r (D x)).toLinearMap)
    (hd.injective x hy)
  obtain ⟨v,hv⟩ := hsur u
  change packMatrix r (D x) v = u at hv
  rw [← hv]
  exact congrArg (packMatrix r (D x)) (funext fun a ↦ (hd.recover v hy a).symm)

def dagger (R : System n r s 1) (D : Chart n → Block r) (H : Chart n → Block s) :
    System n s r 1 := (unweight D).comp (R.adj.comp (weight H))

theorem Smooth.dagger (h : R.Smooth U) (hU : IsOpen U)
    (hd : FrameWeight U D) (hh : FrameWeight U H) : (R.dagger D H).Smooth U :=
  (unweight_smooth hU hd).comp (h.adj.comp (weight_smooth hh))

theorem dagger_symbol (R : System n r s 1) (hd : FrameWeight U D)
    (H : Chart n → Block s) (hx : x ∈ U) (ξ : Chart n) (u : Fiber s) (v : Fiber r) :
    gramPair (D x) ((R.dagger D H).principal x ξ u) v =
      -gramPair (H x) u (R.principal x ξ v) := by
  rw [dagger,comp_principal,comp_principal,weight_principal]
  let t := R.adj.principal x ξ (packMatrix s (H x) u)
  have he : packMatrix r (D x) ((unweight D).principal x ξ t) = t := weight_unweight hd hx t
  change dot (packMatrix r (D x) ((unweight D).principal x ξ t)) v = _
  rw [he]
  simpa only [pow_one,neg_one_mul,t,gramPair,dot] using R.adj_symbol x ξ (packMatrix s (H x) u) v

theorem dagger_act (h : R.Smooth U) (hU : IsOpen U)
    (hd : FrameWeight U D) (hh : FrameWeight U H)
    {u : Chart n → Fiber s} (hu : ContDiffOn ℝ ∞ u U) (hx : x ∈ U) :
    packMatrix r (D x) ((R.dagger D H).act u x) = R.adj.act ((weight H).act u) x := by
  have hi := h.adj.comp (weight_smooth hh)
  rw [dagger,comp_act hU (unweight_smooth hU hd) hi hu hx]
  exact (weight_unweight hd hx ((R.adj.comp (weight H)).act u x)).trans
    (comp_act hU h.adj (weight_smooth hh) hu hx)

theorem dagger_integral (h : R.Smooth U) (hU : IsOpen U)
    (hd : FrameWeight U D) (hh : FrameWeight U H)
    {u : Chart n → Fiber s} (hu : ContDiffOn ℝ ∞ u U) (hv : ContDiffOn ℝ ∞ v U)
    (hs : CompactIn U u ∨ CompactIn U v) :
    (∫ y,gramPair (H y) (u y) (R.act v y)) =
      ∫ y,gramPair (D y) ((R.dagger D H).act u y) (v y) := by
  refine (R.adj_pair hU h (smooth_act hU (weight_smooth hh) hu) hv
    (hs.imp (·.apply (weight H)) id)).trans ?_
  apply integral_congr_ae
  filter_upwards with y
  by_cases hy : y ∈ U
  · exact congrArg (fun b ↦ dot b (v y)) (dagger_act h hU hd hh hu hy).symm
  rcases hs with hs|hs
  · have hz := image_eq_zero_of_notMem_tsupport fun hz ↦
      hy (((hs.apply (weight H)).apply R.adj).2 hz)
    have hz' := image_eq_zero_of_notMem_tsupport fun hz ↦ hy ((hs.apply (R.dagger D H)).2 hz)
    rw [hz,hz']
    simp [gramPair,dot]
  · rw [image_eq_zero_of_notMem_tsupport fun hz ↦ hy (hs.2 hz)]
    simp [dot,gramPair]

end System

end ANNS.Hodge
