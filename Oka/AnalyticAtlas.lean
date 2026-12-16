module

public import Oka.SteinIntersections

/-! A Stein basis from ordinary local embeddings of a reduced analytic space.
Intersect with polydiscs whose closures stay in the chart. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Stein Transfer AnalyticSheaf Metric
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {A : Functions X} {B : Functions Y}
variable {U V W : Opens X} {j : X → Y} {d : ℕ}


theorem Chart.presentation (c : Chart A B j) {u : Y → (Fin d → ℂ)} (b : Presentation B u) :
    Presentation A (u ∘ j) where
  embedding := b.embedding.comp c.emb.isEmbedding
  analytic p := by
    obtain ⟨n,g,hg,he⟩ := b.analytic (j p)
    have ho : ∀ᶠ z in 𝓝 (u (j p)), ∀ y, u y = z → y ∈ Set.range j := by
      rw [← eventually_comap,← b.embedding.toIsInducing.nhds_eq_comap]
      exact c.emb.isOpen_range.mem_nhds (mem_range_self p)
    refine ⟨n,g,hg,?_⟩
    filter_upwards [ho,he] with z hz h
    rw [← h]
    constructor
    · rintro ⟨x,rfl⟩
      exact ⟨j x,rfl⟩
    · rintro ⟨y,rfl⟩
      obtain ⟨x,rfl⟩ := hz y rfl
      exact ⟨x,rfl⟩
  pull U g hg := by
    let V : Opens Y := ⟨j '' U,c.emb.isOpenMap _ U.isOpen⟩
    have h : MapsTo j U V := mapsTo_image _ _
    obtain ⟨t,ht⟩ := b.pull V g (by rintro _ ⟨x,hx,rfl⟩; exact hg x hx)
    obtain ⟨s,hs⟩ := c.pull h t
    exact ⟨s,fun x => (hs x (h x.property)).trans (ht _)⟩
  localRep p U hp a := by
    obtain ⟨D,b',hD,he⟩ := c.forward U a
    have h : MapsTo j U D := by rw [hD]; exact mapsTo_image _ _
    obtain ⟨g,hg,eq⟩ := b.localRep _ D (h hp) b'
    refine ⟨g,hg,?_⟩
    filter_upwards [(c.emb.continuous.tendsto p).eventually eq] with x hx hU
    exact (he ⟨x,hU⟩ (h hU)).trans (hx _)

theorem ball_stein {u : X → (Fin d → ℂ)} (b : Presentation A u)
    (z : Fin d → ℂ) {r : ℝ} (hr : 0 < r)
    (hi : ∀ x, u x ∈ ball z r)
    (hc : ∀ t : ℝ, t < r → IsCompact (u ⁻¹' closedBall z t)) : IsStein A := by
  apply b.stein
  intro K hK
  have bound : ∃ t : ℝ, 0 ≤ t ∧ t < r ∧ ∀ x ∈ K, dist (u x) z ≤ t := by
    rcases K.eq_empty_or_nonempty with h|h
    · exact ⟨0,le_rfl,hr,by simp [h]⟩
    obtain ⟨x,hx,he⟩ := hK.exists_isMaxOn h (b.embedding.continuous.dist
      (continuous_const (y := z))).continuousOn
    exact ⟨_,dist_nonneg,mem_ball.mp (hi x),fun _ hy => he hy⟩
  obtain ⟨t,ht,htr,he⟩ := bound
  apply (hc t htr).of_isClosed_subset (A.hull_closed _)
  intro x hx
  rw [mem_preimage,mem_closedBall,dist_eq_norm]
  apply (pi_norm_le_iff_of_nonneg ht).mpr
  intro i
  obtain ⟨s,hs⟩ := b.pull ⊤ (fun w => w i - z i)
    (fun _ _ => ((ContinuousLinearMap.proj i : (Fin d → ℂ) →L[ℂ] ℂ).analyticAt _).sub
      analyticAt_const)
  have h (y : X) : A.val s y = (u y - z) i := hs ⟨y,trivial⟩
  rw [← h]
  apply hx s
  intro y hy
  rw [h]
  exact (norm_le_pi_norm _ _).trans (by rw [← dist_eq_norm]; exact he y hy)

def LocalEmbeddings (A : Functions X) : Prop :=
  ∀ p : X, ∃ (U : Opens X) (_ : p ∈ U) (d : ℕ) (f : U → (Fin d → ℂ)),
    Presentation (onOpen A U) f


theorem LocalEmbeddings.atlas [LocallyCompactSpace X] (a : LocalEmbeddings A) : Atlas A := by
  intro p D hp
  obtain ⟨U,hu,d,f,b⟩ := a p
  let _ : LocallyCompactSpace U := U.isOpen.locallyCompactSpace
  let x : U := ⟨p,hu⟩
  obtain ⟨K,hK,hx,hD⟩ := exists_compact_subset
    (D.isOpen.preimage (continuous_subtypeVal (p := (· ∈ U)))) (show x.val ∈ D from hp)
  have ne : ∀ᶠ z in 𝓝 (f x), ∀ y, f y = z → y ∈ K := by
    rw [← eventually_comap,← b.embedding.toIsInducing.nhds_eq_comap]
    exact mem_interior_iff_mem_nhds.mp hx
  obtain ⟨r,hr,he⟩ := Metric.mem_nhds_iff.mp ne
  let L : Opens U := ⟨f ⁻¹' ball (f x) r,isOpen_ball.preimage b.embedding.continuous⟩
  have inK (y : U) (hy : y ∈ L) : y ∈ K := he hy y rfl
  let V := Open.up U L
  let i : V ≤ U := Open.up_le U
  let j : V → U := Set.inclusion i
  have inside (y : V) : j y ∈ L := (Open.up_mem U (j y)).mp y.property
  refine ⟨V,?_,(Open.up_mem U x).mpr (mem_ball_self hr),?_⟩
  · rintro _ ⟨y,hy,rfl⟩
    exact hD (inK y hy)
  apply ball_stein ((chart_of_le A i).presentation b) (f x) hr inside
  intro t ht
  apply (Topology.IsEmbedding.inclusion i).isCompact_iff.mpr
  have eq : j '' ((f ∘ j) ⁻¹' closedBall (f x) t) = K ∩ f ⁻¹' closedBall (f x) t := by
    ext y
    constructor
    · rintro ⟨z,hz,rfl⟩
      exact ⟨inK _ (inside z),hz⟩
    · rintro ⟨_,hy⟩
      exact ⟨⟨y.val,(Open.up_mem U y).mpr (closedBall_subset_ball ht hy)⟩,hy,rfl⟩
  exact (congrArg IsCompact eq).mpr
    (hK.inter_right (isClosed_closedBall.preimage b.embedding.continuous))

end Oka.Grauert
