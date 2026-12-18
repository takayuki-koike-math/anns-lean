module

public import Oka.SmoothCurveOrder
public import Oka.SmoothCurveComparison

/-! The zeros near a point of a nonzero analytic germ on a smooth curve lie in the zeros of every function vanishing there. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.SmoothCurve
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf Cartan Parameter ComplexStalk Adic StalkRing StalkModule RingTheory.Sequence Stein.Open Locality LocalAdic RegularSequence LocalBase
variable {Y : Type} [TopologicalSpace Y] {B : Functions Y}
variable {U V W : Opens Y} {p : Y} {Z : Set Y}
variable (b : Atlas B) (P : LocalBase.Family (unthick B)) (n : ∀ y, (P.equations y).list.length = 1)

theorem power_zero {m : ℕ} {g : Coeff B.R V} {s : Coeff B.R U}
    {hv : p ∈ V} {hu : p ∈ U}
    (e : StalkRing.germ B.R hv g ∣ (StalkRing.germ B.R hu s)^m) :
    ∀ᶠ y in 𝓝 p, ∀ (hy : y ∈ V) (hz : y ∈ U),
      B.ev ⟨y,hy⟩ g = 0 → B.ev ⟨y,hz⟩ s = 0 := by
  obtain ⟨r,hr⟩ := e
  obtain ⟨W,i,hw,c,rfl⟩ := StalkRing.repr r hv
  rw [← StalkRing.restrict B.R i hw,← map_mul,← map_pow] at hr
  obtain ⟨L,h,j,k,t⟩ := StalkRing.common hr
  filter_upwards [L.isOpen.mem_nhds h] with y hy _ _ z
  have r := congrArg (B.ev (⟨y,hy⟩ : L)) t
  rw [B.res,B.res,map_pow,map_mul,B.res,z,zero_mul] at r
  exact eq_zero_of_pow_eq_zero r

theorem generator (b : Atlas B) (Q : Equations B.R p (maximal (unthick B) p))
    (a : Q.list.length = 1) :
    let _ := StalkRing.ring (unthick B) p
    let _ := StalkRing.isLocal (unthick B) b p
    ∃ t : stalk B.R p, Ideal.span {t} = IsLocalRing.maximalIdeal (stalk B.R p) := by
  let _ := StalkRing.ring (unthick B) p
  let _ := StalkRing.isLocal (unthick B) b p
  have h := LocalBase.generated Q
  have e : (localGerms Q.U Q.x Q.list).length = 1 := by
    simpa only [localGerms,List.length_map] using a
  obtain ⟨t,ht⟩ := List.length_eq_one_iff.mp e
  dsimp only at h
  rw [ht,Ideal.ofList_singleton] at h
  exact ⟨t,h.trans (maximal_eq (unthick B) b p)⟩

include n in
theorem vanishing (g : Coeff B.R V) (s : Coeff B.R U) (hv : p ∈ V)
    (hu : p ∈ U) (h : StalkRing.germ B.R hv g ≠ 0) (z : B.ev ⟨p,hu⟩ s = 0)
    (b : Atlas B) :
    ∀ᶠ y in 𝓝 p, ∀ (hy : y ∈ V) (hz : y ∈ U),
      B.ev ⟨y,hy⟩ g = 0 → B.ev ⟨y,hz⟩ s = 0 := by
  let _ := StalkRing.ring (unthick B) p
  let _ := StalkRing.isLocal (unthick B) b p
  have := StalkRing.noetherian (unthick B) b p
  obtain ⟨t,e⟩ := generator b (P.equations p) (n p)
  have m : StalkRing.germ B.R hu s ∈ IsLocalRing.maximalIdeal (stalk B.R p) := by
    rw [← maximal_eq (unthick B) b p,mem_maximal,eval_germ]
    exact z
  obtain ⟨j,hj⟩ := power e h m
  exact power_zero hj
end Oka.Grauert.SmoothCurve
