module

public import ANNS.ChapterI.CellComparison
public import ANNS.ChapterI.CellExtension
public import Mathlib.Topology.Connected.TotallyDisconnected

/-! # The uniqueness half of van Kampen for a family of cones
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1200000
open Set Function Topology unitInterval
open scoped Classical

namespace ANNS.AlgebraicTopology.Cell


namespace Cylinder

variable {A X D Y G : Type*} [TopologicalSpace A] [TopologicalSpace X]
  [TopologicalSpace D] [TopologicalSpace Y] [Group G] {f : C(A,X)} {g : C(A,D)}

open Space
variable {w v : (I → Space f g) → G} [Nonempty A] {l : X → G} {r : D → G}

theorem across_base (hw : FlatOn univ w) (p : I → Space f g) (hp : Continuous p)
    (h : ∀ t,p t ∈ L f g) :
    w (base ∘ (foot ∘ p)) * w (fromBase (p 1)) = w (fromBase (p 0)) * w p := by
  have hc := fromBase_cont.comp_continuous hp h
  have e := hw.square (fun z ↦ fromBase (p z.1) z.2)
    ((hc.comp continuous_fst).eval continuous_snd) (fun _ ↦ trivial)
  rw [show (fun t ↦ fromBase (p t) 0) = base ∘ (foot ∘ p) from
      funext fun t ↦ (fromBase_ends (h t)).1,
    show (fun t ↦ fromBase (p t) 1) = p from funext fun t ↦ (fromBase_ends (h t)).2] at e
  exact e

theorem across_tip [DiscreteTopology D] (hw : FlatOn univ w)
    (p : I → Space f g) (hp : Continuous p) (h : ∀ t,p t ∈ R f g) :
    w p * w (toTip (p 1)) = w (toTip (p 0)) * 1 := by
  have hc := toTip_cont.comp_continuous hp h
  have he := (vertex_cont.comp_continuous hp h).isConst_of_preconnectedSpace
  have e := hw.square (fun z ↦ toTip (p z.1) z.2)
    ((hc.comp continuous_fst).eval continuous_snd) (fun _ ↦ trivial)
  rw [show (fun t ↦ toTip (p t) 0) = p from funext fun t ↦ (toTip_ends (h t)).1,
    show (fun t ↦ toTip (p t) 1) = fun _ ↦ tip (vertex (p 0)) from
      funext fun t ↦ (toTip_ends (h t)).2.trans (congrArg tip (he t 0)),hw.const _ trivial] at e
  exact e

def matchWeight (w v : (I → Space f g) → G) (l : X → G) (r : D → G) (z : Space f g) :=
  if z ∈ L f g then (w (fromBase z))⁻¹ * l (foot z) * v (fromBase z)
  else w (toTip z) * r (vertex z) * (v (toTip z))⁻¹

theorem match_base (hw : FlatOn univ w) (hv : FlatOn univ v) (l : X → G) (r : D → G) (x : X) :
    matchWeight w v l r (base x) = l x := by
  rw [matchWeight,ite_eq_left (show base x ∈ L f g from zero_ne_one)]
  change (w (fun _ ↦ base x))⁻¹ * l x * v (fun _ ↦ base x) = l x
  rw [hw.const _ trivial,hv.const _ trivial,inv_one,one_mul,mul_one]

theorem match_tip (hw : FlatOn univ w) (hv : FlatOn univ v)
    (hk : ∀ a,w (ray f g a) * r (g a) = l (f a) * v (ray f g a))
    {z : Space f g} (hz : z ∈ R f g) :
    matchWeight w v l r z = w (toTip z) * r (vertex z) * (v (toTip z))⁻¹ := by
  unfold matchWeight
  split
  case isFalse => rfl
  case isTrue h =>
    cases z with
    | base => exact (hz rfl).elim
    | tip => exact (h rfl).elim
    | band a t h₀ h₁ =>
      have hw' := hw.cut (continuous_ray a) (fun _ ↦ trivial) 0 t 1
      have hv' := hv.cut (continuous_ray a) (fun _ ↦ trivial) 0 t 1
      rw [seg_full] at hw' hv'
      change (w (seg (ray f g a) 0 t))⁻¹ * l (f a) * v (seg (ray f g a) 0 t) =
        w (seg (ray f g a) t 1) * r (g a) * (v (seg (ray f g a) t 1))⁻¹
      rw [mul_assoc,inv_mul_eq_iff_eq_mul,← mul_assoc,← mul_assoc,hw',
        eq_mul_inv_iff_mul_eq]
      rw [mul_assoc (l _),hv']
      exact (hk a).symm

/-- Uniqueness up to change of paths to the basepoint. -/
theorem compare [DiscreteTopology D] (hw : FlatOn univ w) (hv : FlatOn univ v)
    (hl : Related (fun p ↦ w (base ∘ p)) (fun p ↦ v (base ∘ p)) l)
    (hk : ∀ a,w (ray f g a) * r (g a) = l (f a) * v (ray f g a)) :
    ∃ d,Related w v d ∧ ∀ x,d (base x) = l x := by
  refine ⟨matchWeight w v l r,?_,match_base hw hv l r⟩
  let S : Bool → Set (Space f g) := fun b ↦ if b then L f g else R f g
  apply related_of_local hw hv (S := S) (by intro i;cases i;exact openR;exact openL)
    (fun z ↦ (cover z).elim (fun h ↦ ⟨true,h⟩) (fun h ↦ ⟨false,h⟩))
  intro i p hp h
  cases i with
  | true =>
    rw [matchWeight,matchWeight,ite_eq_left (show p 1 ∈ L f g from h 1),
      ite_eq_left (show p 0 ∈ L f g from h 0)]
    exact slide (across_base hw p hp h) (across_base hv p hp h)
      (hl _ (foot_cont.comp_continuous hp h))
  | false =>
    rw [match_tip hw hv hk (h 1),match_tip hw hv hk (h 0)]
    apply slide_back (across_tip hw p hp h) (across_tip hv p hp h)
    simpa only [comp_apply,one_mul,mul_one] using
      congrArg r ((vertex_cont.comp_continuous hp h).isConst_of_preconnectedSpace 1 0)


end Cylinder

end ANNS.AlgebraicTopology.Cell
