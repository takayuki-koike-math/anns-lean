module

public import Oka.AnalyticDimensionLocus
public import Oka.AnalyticSetsIdentity

/-! An irreducible analytic set is pure dimensional. The proof uses density of the complement of a proper analytic subset and the small part of the local dimension decomposition. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.AnalyticDimension
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf StalkRing Normalize AnalyticGerm
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {A : Functions X} {B : Functions Y} {x p : X} {y : Y}
variable {E F K : Set X} {U : Opens X}

open scoped ENat
open AnalyticSets

theorem has_interior (a : Atlas A) (h : AnalyticSubset A E) {d : WithBot ℕ∞}
    (hd : ⊥ < d) (hp : p ∈ locus A E d) :
    ∃ x ∈ E, ∀ᶠ z in 𝓝 x, z ∈ E → z ∈ locus A E d := by
  obtain ⟨n,Z,u,v,m⟩ := exists_model a p
  obtain ⟨L,hL,r,k⟩ := (strata (part_analytic m h) hd).2
  have high : d ≤ dim (part Z v E) (u p) := (dimension_model m E) ▸ hp.2
  have t : ∃ᶠ z in 𝓝 (u p), z ∈ part Z v E ∧ z ∉ L := by
    by_contra! l
    have b : ∀ᶠ z in 𝓝 (u p), z ∈ part Z v E → z ∈ L := by
      filter_upwards [l] with z hz
      tauto
    exact r.not_ge (high.trans (quotient_le (Third.ideal_anti b)))
  have j : ∃ᶠ x in 𝓝 p, x ∈ E ∧ u x ∉ L := by
    apply m.atPoint.back.frequently
    rw [frequently_nhdsWithin_iff]
    apply (t.and_eventually (eventually_nhdsWithin_iff.mp m.atPoint.right)).mono
    rintro z ⟨⟨⟨hz,he⟩,hl⟩,hu⟩
    exact ⟨⟨he,by rw [hu hz]; exact hl⟩,hz⟩
  obtain ⟨x,⟨hx,t⟩,b,s,g⟩ := (j.and_eventually (m.near.and
    (m.atPoint.cont.eventually ((Third.analytic_near hL).and k.eventually_nhds)))).exists
  refine ⟨x,hx,?_⟩
  filter_upwards [b.near,b.atPoint.cont.eventually g,
    b.atPoint.cont.eventually (Third.analytic_away s t)] with y l hy hn he
  refine ⟨he,?_⟩
  rw [dimension_model l]
  exact le_of_not_gt (fun w => hn (hy ⟨l.atPoint.mem,show v (u y) ∈ E by
    rwa [l.atPoint.left]⟩ w))

variable [T2Space X] [LocallyCompactSpace X] [SecondCountableTopology X]

theorem pure (a : Atlas A) (h : AnalyticSubset A E) (r : Irreducible A E)
    (hp : p ∈ E) (hx : x ∈ E) : localDim A E p = localDim A E x := by
  suffices ∀ y ∈ E, ∀ z ∈ E, localDim A E y ≤ localDim A E z from
    le_antisymm (this p hp x hx) (this x hx p hp)
  intro y hy z hz
  have l : ⊥ < localDim A E y := by
    obtain ⟨n,e⟩ := localDim_finite a hy
    rw [e]
    exact WithBot.bot_lt_coe _
  obtain ⟨w,hw,b⟩ := has_interior a h l (p := y) ⟨hy,le_rfl⟩
  exact (r.identity a h (locus_analytic a h l) hw b hz).2

theorem pure_dimension (a : Atlas A) (h : AnalyticSubset A E) (r : Irreducible A E) :
    ∃ d : ℕ, ∀ x ∈ E, localDim A E x = d := by
  obtain ⟨p,hp⟩ := r.1
  obtain ⟨d,t⟩ := localDim_finite a hp
  exact ⟨d,fun _ hx => (pure a h r hx hp).trans t⟩
end Oka.Grauert.AnalyticDimension
