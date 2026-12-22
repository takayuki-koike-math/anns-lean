module

public import ANNS.ChapterIII.CurveLiftTermination
public import ANNS.ChapterIII.CurveResolveDiscrete

/-! # ANNS III.2.71–72. Every thin analytic subset of a smooth curve of mixed dimension is simple normal crossings -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 246000

namespace ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.CurveBlowup

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite AlgebraicGeometry
open ANNS.ChapterII ANNS.ChapterII.Ringed LocRingSpC Filter Set
open scoped Topology Classical
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 7400
open ANNS.ChapterIII.ComplexTangent
open Modification Cartier Cartier.Pullback IdentityGluing
open Dimension Reduction LocalCoordinates IsLocalRing
open Atlas.Ramification (FiniteMap)
open scoped ENat
attribute [local instance] OpenLift.incl_open
variable {R T S L N : LocRingSpC} {n m d : ℕ} {x : R.space} {y : T.space} {z : S.space}
    {π : T ⟶ R} {q : S ⟶ T} {f : N ⟶ R} {u : N ⟶ T} {v : N ⟶ S}
    {A W E K : Set R.space}

open Crossings

theorem chart_one (h : IsComplexManifold R) (hd : ∀ p, localDim R p ≤ 1)
    (hc : Dense Aᶜ) (hx : x ∈ A) : ModeledAt R x 1 := by
  apply (Dimension.smooth_iff h.chart x).mp
  obtain ⟨n,hn⟩ := local_finite (example_2_31_i h) x
  have he : n ≤ 1 := by
    have hh := hd x
    rw [hn] at hh
    exact_mod_cast hh
  have hn0 : n ≠ 0 := by
    rintro rfl
    rw [Nat.cast_zero] at hn
    obtain ⟨y,hy,hy'⟩ := hc.inter_open_nonempty _
      ((zero_iff_isolated (example_2_31_i h) x).mp hn) ⟨x,rfl⟩
    exact hy' ((show y = x from hy).symm ▸ hx)
  rw [hn,show n = 1 by omega]

theorem discrete_normal (h : ModeledAt R x 1) (ha : _root_.IsDiscrete A)
    (hx : x ∈ A) : NormalAt R A x := by
  obtain ⟨U,ho,he⟩ := isDiscrete_iff_forall_mem_exists_isOpen.mp ha x hx
  have hu : x ∈ U := (show x ∈ U ∩ A by rw [he]; exact rfl).1
  obtain ⟨a,ha⟩ := h.patch
  let j : Fin a.dim := ⟨0,by omega⟩
  refine ⟨a,{j},Finset.singleton_nonempty _,?_⟩
  have ht : Tendsto a.i.val.base (𝓝 a.center) (𝓝 x) := by
    rw [← (congrArg (fun p : R.space => 𝓝 p) a.atCenter)]
    exact a.i.val.base.hom.continuous.tendsto _
  filter_upwards [ht.eventually (ho.eventually_mem hu)] with q hq
  constructor
  · intro hm
    have hqx : a.i.val.base q = x := he.le ⟨hq,hm⟩
    have eq : q = a.center := a.immersion.base_open.injective (hqx.trans a.atCenter.symm)
    exact ⟨j,Finset.mem_singleton_self _,by rw [eq]⟩
  rintro ⟨k,_,hk⟩
  have eq : q = a.center := by
    apply Subtype.ext
    funext i
    have : i = k := Fin.ext (by omega)
    exact this.symm ▸ hk
  rwa [eq,a.atCenter]

theorem simple (h : IsComplexManifold R) (hd : ∀ p, localDim R p ≤ 1)
    (ha : AnalyticSubset R A) (hc : Dense Aᶜ) : Simple R A := by
  have k := example_2_31_i h
  have hv : Modules.Invertible (vanishing R A).asModule := by
    apply invertible_of_principal_stalks h (finite_vanishing k ha) _ (principal_germ h hd _)
    rwa [support_vanishing ha]
  have hs := SurfaceDescent.support_of_invertible h hv
  rw [support_vanishing ha] at hs
  apply SurfaceDescent.simple_of_points hs
  obtain ⟨he,_,hg⟩ := Curve.thin k hd ha hc
  intro x hx
  obtain ⟨n,hn⟩ := hg x hx
  exact SurfaceDescent.simple_one k ha (discrete_normal (chart_one h hd hc hx) he hx) hn

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.CurveBlowup
