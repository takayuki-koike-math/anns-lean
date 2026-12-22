module

public import ANNS.ChapterI.HausdorffCompacts
public import Mathlib.Topology.UniformSpace.HeineCantor
public import Mathlib.Topology.MetricSpace.UniformConvergence

/-! # ANNS III.3.19. Limits of images in the Hausdorff metric -/

@[expose] public section
noncomputable section

open Set Metric Filter Topology TopologicalSpace

namespace ANNS.ChapterIII.Dynamics.Perez

variable {X Y : Type*} [MetricSpace X] [MetricSpace Y]
    {L : NonemptyCompacts X} {A : ℕ → NonemptyCompacts X}
    {Q : Set X} {f : X → Y} {F : ℕ → X → Y}

/-- Boundary contact, the distinguished point and containment in the closed
domain all pass to the Hausdorff limit. -/
theorem limit_contact {U : Set X} {p : X} (ha : Tendsto A atTop (𝓝 L))
    (hu : ∀ i, (A i : Set X) ⊆ closure U)
    (hp : ∀ i, p ∈ A i) (hb : ∀ i, ((A i : Set X) ∩ frontier U).Nonempty) :
    (L : Set X) ⊆ closure U ∧ p ∈ L ∧ ((L : Set X) ∩ frontier U).Nonempty := by
  refine ⟨(NonemptyCompacts.isClosed_subsets_of_isClosed isClosed_closure).mem_of_tendsto ha
    (Eventually.of_forall hu), ?_,
    (NonemptyCompacts.isClosed_inter_nonempty_of_isClosed isClosed_frontier).mem_of_tendsto ha
      (Eventually.of_forall hb)⟩
  have hs : {p} ⊆ (L : Set X) := (NonemptyCompacts.isClosed_supersets {p}).mem_of_tendsto ha
    (Eventually.of_forall (fun i => singleton_subset_iff.mpr (hp i)))
  exact hs rfl

/-- A compact image only needs continuity on the set containing it. -/
def compactImage (L : NonemptyCompacts X) (f : X → Y) (hs : (L : Set X) ⊆ Q)
    (hc : ContinuousOn f Q) : NonemptyCompacts Y :=
  ⟨⟨f '' (L : Set X), L.isCompact.image_of_continuousOn (hc.mono hs)⟩, L.nonempty.image f⟩

/-- Both the compacta and the maps may vary. -/
theorem limit_images (ha : Tendsto A atTop (𝓝 L))
    (hq : IsCompact Q) (hs : (L : Set X) ⊆ Q) (ht : ∀ i, (A i : Set X) ⊆ Q)
    (hc : ContinuousOn f Q) (hF : ∀ i, ContinuousOn (F i) Q)
    (hf : TendstoUniformlyOn F f atTop Q) :
    Tendsto (fun i => compactImage (A i) (F i) (ht i) (hF i))
      atTop (𝓝 (compactImage L f hs hc)) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have h : 0 < ε/3 := by positivity
  obtain ⟨δ,hδ,hd⟩ := Metric.uniformContinuousOn_iff_le.mp
    (hq.uniformContinuousOn_of_continuous hc) (ε/3) h
  filter_upwards [Metric.tendsto_nhds.mp ha δ hδ, Metric.tendstoUniformlyOn_iff.mp hf (ε/3) h]
    with i hi hfi
  have hk (x : X) (hx : x ∈ A i) (y : X) (hy : y ∈ L) (hxy : dist x y < δ) :
      dist (F i x) (f y) ≤ ε/3 + ε/3 := by
    have hi' := hfi x (ht i hx)
    rw [dist_comm] at hi'
    exact (dist_triangle _ (f x) _).trans (add_le_add hi'.le (hd x (ht i hx) y (hs hy) hxy.le))
  have hh := ANNS.HausdorffCompacts.mem_admissibleRadii_of_dist_lt hi
  change hausdorffDist (F i '' (A i : Set X)) (f '' (L : Set X)) < ε
  refine lt_of_le_of_lt (hausdorffDist_le_of_mem_dist (add_nonneg h.le h.le) ?_ ?_)
    (by linarith)
  · rintro _ ⟨x,hx,rfl⟩
    obtain ⟨y,hy,hxy⟩ := (infDist_lt_iff L.nonempty).mp (hh.2.1 x hx)
    exact ⟨_,⟨y,hy,rfl⟩,hk x hx y hy hxy⟩
  · rintro _ ⟨y,hy,rfl⟩
    obtain ⟨x,hx,hxy⟩ := (infDist_lt_iff (A i).nonempty).mp (hh.2.2 y hy)
    rw [dist_comm] at hxy
    exact ⟨_,⟨x,hx,rfl⟩,(dist_comm _ _).le.trans (hk x hx y hy hxy)⟩

theorem limit_invariant {f : X → X} {F : ℕ → X → X} (ha : Tendsto A atTop (𝓝 L))
    (hq : IsCompact Q) (hs : (L : Set X) ⊆ Q) (ht : ∀ i, (A i : Set X) ⊆ Q)
    (hc : ContinuousOn f Q) (hF : ∀ i, ContinuousOn (F i) Q)
    (hf : TendstoUniformlyOn F f atTop Q)
    (he : ∀ i, F i '' (A i : Set X) = (A i : Set X)) : f '' (L : Set X) = (L : Set X) := by
  have hm := limit_images ha hq hs ht hc hF hf
  have h : (fun i => compactImage (A i) (F i) (ht i) (hF i)) = A :=
    funext fun i => SetLike.coe_injective (he i)
  rw [h] at hm
  exact congrArg (fun B : NonemptyCompacts X => (B : Set X)) (tendsto_nhds_unique hm ha)

end ANNS.ChapterIII.Dynamics.Perez
