module

public import ANNS.ChapterIII.SurfaceFrameStalk

/-! # ANNS III.2.71–72. Strict equations and their Tjurina numbers in stalks of a surface -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 246000

namespace ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.SurfaceDescent.Curve

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite AlgebraicGeometry
open ANNS.ChapterII ANNS.ChapterII.Ringed LocRingSpC Filter Set
open scoped Topology Classical
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 7400
variable {R T S L : LocRingSpC}
open Modification Cartier Cartier.Pullback LocalEquation Crossings Components
open IdentityGluing.OpenRestriction PointPrincipal
open scoped ENat
attribute [local instance] OpenLift.incl_open
variable {π : T ⟶ R} {ρ : S ⟶ T} {i : T ⟶ R}
    {W Z E G : Set R.space} {A : Set T.space} {x : R.space} {y : T.space}
    {n m k : ℕ} {I : DefiningIdeal R}
open PointBlowup ANNS.ChapterIII.ComplexTangent
open Atlas.ChartModel
variable {X : Type} [TopologicalSpace X] {M : Atlas X} {p : X}
    {B C : Set X}
open IsLocalRing LocalCoordinates

theorem tj_isolated (h : IsComplexManifold R) (hd : ModeledAt R x 2)
    {a : LocalRing R x} (hn : a ≠ 0) (hr : (Ideal.span {a}).IsRadical) :
    maximalIdeal (LocalRing R x) ≤ (tj R x a).radical := by
  obtain ⟨hn',hi,hf⟩ := (corollary_2_5 h).2 x
  exact jac_isolated (frame h hd) (surface_dimension h hd) hn hr

structure Transform (π : T ⟶ R) (y : T.space)
    (a : LocalRing R (π.val.base y)) (s w : LocalRing T y) (m : ℕ) : Prop where
  order : Exact a (m+1)
  fiber : Ideal.map (sharp π y) (maximalIdeal (LocalRing R (π.val.base y))) = Ideal.span {s}
  exceptional : Prime s
  factor : sharp π y a = s ^ (m+1) * w
  proper : ¬ s ∣ w
  reduced : (Ideal.span {w}).IsRadical
  meet : maximalIdeal (LocalRing T y) ≤ (Ideal.span {s,w}).radical
  transverse : m = 0 → maximalIdeal (LocalRing T y) ≤ Ideal.span {s,w}
  shorter : a ∈ maximalIdeal (LocalRing R (π.val.base y)) ^ 2 →
    Order.coheight (tj T y w) + 1 ≤ Order.coheight (tj R (π.val.base y) a)

theorem transform (h : IsComplexManifold R) (g : IsComplexManifold T)
    (hd : ModeledAt R (π.val.base y) 2) (hy : ModeledAt T y 2)
    (hc : HasChart (sharp π y))
    {a : LocalRing R (π.val.base y)} (hn : a ≠ 0) (hr : (Ideal.span {a}).IsRadical)
    (ha : a ∈ maximalIdeal (LocalRing R (π.val.base y))) :
    ∃ s w m, Transform π y a s w m := by
  have := ((corollary_2_5 h).2 (π.val.base y)).1
  obtain ⟨hb,hi,hf⟩ := (corollary_2_5 g).2 y
  obtain ⟨u,v,s,t,c⟩ := hc
  obtain ⟨m,hm⟩ := exact_order hn ha
  obtain ⟨w,he⟩ := c.divides hm.mem
  have hf' := frame h hd
  have hg := frame g hy
  obtain ⟨d⟩ := hg.pair c.above
  have hj := tj_isolated h hd hn hr
  refine ⟨s,w,m,hm,c.pull_max,(d.first_irreducible c.s_mem).prime,he,
    strict_coprime c hg hm he,transform_reduced c (complex_residue R _) hf' hg
      (compatible π y) hm he hj,strict_intersection c hm he,?_,?_⟩
  · intro hz
    have ht := c.slope_order (J := Ideal.span {s,w}) hm.mem hm.next he
      (Ideal.subset_span (by simp)) (Ideal.subset_span (by simp))
    rw [hz,zero_add,pow_one] at ht
    rw [c.above,Ideal.span_insert]
    exact sup_le ((Ideal.span_singleton_le_iff_mem _).mpr (Ideal.subset_span (by simp)))
      ((Ideal.span_singleton_le_iff_mem _).mpr ht)
  intro hs
  exact (jac_drop c (complex_residue R _) hf' (compatible π y) d he hm
    (fun ht => (jac_unit_iff hf' ha).mp ht hs) hj).2

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.SurfaceDescent.Curve
