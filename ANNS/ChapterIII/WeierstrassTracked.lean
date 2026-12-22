module

public import ANNS.ChapterIII.WeierstrassKnownOps
public import ANNS.ChapterIII.WeierstrassOrderTests

/-! # Recovering finite simplex coordinates from a linear expansion -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1500000

open scoped Classical
open Set Topology Filter ANNS.SimplicialStars
namespace ANNS.ChapterIII.Triangulations.WeierstrassLift

variable {X Y ι E F : Type} [TopologicalSpace X] [TopologicalSpace Y]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {d : Y → E} {T : Triangulation X ι} {p : Y → X} {s : Finset ι}

def Tracked (T : Triangulation X ι) (e : X → F) : Prop :=
  ∀ (D G : Type) [TopologicalSpace D] [CompactSpace D] [NormedAddCommGroup G] [NormedSpace ℝ G]
    [FiniteDimensional ℝ G] (a : D → G) (x : D → X), Continuous x →
      Known a (e ∘ x) → ∀ i, Known a (fun t => (T.homeomorph (x t)).val i)

theorem core_of_image [CompactSpace Y] (T : Triangulation X ι) (hp : Continuous p) :
    ∃ s : Finset ι, ∀ u, p u ∈ core T s := by
  obtain ⟨s,hs⟩ := core_around T (isCompact_range hp)
  exact ⟨s,fun u => interior_subset (hs (mem_range_self u))⟩

theorem order_mem (T : Triangulation X ι) (s : Finset ι) {v w : ↥s → ℝ} (h : OrderTests v w) :
    v ∈ range (fun u : core T s => coords T s u.val) ↔
      w ∈ range (fun u : core T s => coords T s u.val) := by
  have lift {a b : ↥s → ℝ} (e : OrderTests a b)
      (ha : a ∈ range (fun u : core T s => coords T s u.val)) :
      b ∈ range (fun u : core T s => coords T s u.val) := by
    obtain ⟨u,rfl⟩ := ha
    obtain ⟨y,he,_⟩ := OrderTests.range (x := u) e
    exact ⟨y,he⟩
  exact ⟨lift h,lift ⟨h.1.symm,fun i => ⟨(h.2.1 i).1.symm,(h.2.1 i).2.symm⟩,
    fun i j => (h.2.2 i j).symm⟩⟩

theorem known_weights [FiniteDimensional ℝ F] {L : X → F} (hs : ∀ u, p u ∈ core T s)
    (hp : Continuous p) (hl : Known d (L ∘ p)) (hi : InjOn L (core T s))
    (A : (↥s → ℝ) →L[ℝ] F) (ha : ∀ x ∈ core T s, A (coords T s x) = L x) :
    ∀ i, Known d (fun u => (T.homeomorph (p u)).val i) := by
  let q (u) := coords T s (p u)
  let R := range (fun x : core T s => coords T s x.val)
  let H (x : F) (w : ↥s → ℝ) := w ∈ R ∧ A w = x
  have hc : Continuous q := (core_embedding T s).continuous.comp (hp.subtype_mk hs)
  have he (x) (w) : H ((L ∘ p) x) w ↔ w = q x := by
    constructor
    · rintro ⟨⟨z,rfl⟩,hz⟩
      have ee := hi z.property (hs x) ((ha _ z.property).symm.trans hz)
      exact congrArg (coords T s) ee
    rintro rfl
    exact ⟨⟨⟨p x,hs x⟩,rfl⟩,ha _ (hs x)⟩
  have hq : Known d q := by
    refine hl.graph hc he ?_
    intro x
    let y := ((L ∘ p) x,q x)
    have hd := (ContinuousLinearMap.snd ℝ F (↥s → ℝ)).analyticAt y
    have ht := Rule.comp (P := OrderTests) hd (order_tests s _)
    have hr := equal_rule ((A.analyticAt _).comp hd)
      ((ContinuousLinearMap.fst ℝ F (↥s → ℝ)).analyticAt y)
    exact (ht.and hr).imp fun _ _ h => and_congr (order_mem T s h.1) h.2
  intro i
  by_cases h : i ∈ s
  · exact hq.eval ⟨i,h⟩
  have hz : (fun u => (T.homeomorph (p u)).val i) = fun _ => 0 := funext fun u => hs u i h
  rw [hz]
  exact hq.const _

theorem Tracked.coords_known [CompactSpace Y] [FiniteDimensional ℝ E] {e : X → F}
    (ht : Tracked T e) (hp : Continuous p) (he : Known d (e ∘ p)) (s : Finset ι) :
    Known d (coords T s ∘ p) :=
  he.pi (fun i => ht Y E d p hp he i.val)

end ANNS.ChapterIII.Triangulations.WeierstrassLift
