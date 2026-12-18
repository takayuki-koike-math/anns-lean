module

public import ANNS.Riemann.GraphBand
public import Mathlib.Topology.Order.IntermediateValue

/-!
# Gaps between continuous graphs in a vertical slab

Values can coincide identically on the slab. Two distinct values at an
interior parameter must stay distinct throughout the open parameter interval.
This keeps their vertical order fixed and makes adjacent graphs bound a
connected open region whose closure is the entire closed band.
-/

@[expose] public section
noncomputable section

namespace ANNS.Riemann

open Set Filter
open scoped Topology

variable {a b x y : ℝ} {f g : ℝ → ℝ} {G : Set (ℝ → ℝ)} {S : Set (ℝ × ℝ)}

/-- The open strip, excluding both vertical ends and both graphs. -/
def openBand (a b : ℝ) (f g : ℝ → ℝ) : Set (ℝ × ℝ) :=
  {p | p.1 ∈ Ioo a b ∧ p.2 ∈ Ioo (f p.1) (g p.1)}

theorem openBand_subset_band : openBand a b f g ⊆ Band a b f g :=
  fun _ hp => ⟨Ioo_subset_Icc_self hp.1, Ioo_subset_Icc_self hp.2⟩

/-- A family whose graphs do not split or cross in the interior of the slab.
Different functions may have the same restriction to this slab. -/
structure IsSlab (a b : ℝ) (G : Set (ℝ → ℝ)) : Prop where
  lt : a < b
  continuous : ∀ f ∈ G, ContinuousOn f (Icc a b)
  noSplit : ∀ f ∈ G, ∀ g ∈ G, ∀ x ∈ Ioo a b, f x ≠ g x → ∀ t ∈ Ioo a b, f t ≠ g t

/-- The open part of a gap contains no value of the family. -/
structure SlabGap (a b : ℝ) (G : Set (ℝ → ℝ)) (f g : ℝ → ℝ) : Prop
    extends IsGraphBand a b f g where
  lower_mem : f ∈ G
  upper_mem : g ∈ G
  gap : ∀ x ∈ Ioo a b, ∀ k ∈ G, k x ∉ Ioo (f x) (g x)

namespace IsSlab

variable (H : IsSlab a b G)
include H

/-- Strict order at one interior parameter determines it at all of them. -/
theorem strict (hf : f ∈ G) (hg : g ∈ G) (hx : x ∈ Ioo a b) (hfg : f x < g x) :
    ∀ t ∈ Ioo a b, f t < g t := by
  intro t ht
  apply lt_of_not_ge
  intro hge
  obtain ⟨z, hz, he⟩ := isPreconnected_Ioo.intermediate_value₂ hx ht
    ((H.continuous f hf).mono Ioo_subset_Icc_self)
    ((H.continuous g hg).mono Ioo_subset_Icc_self) hfg.le hge
  exact H.noSplit f hf g hg x hx hfg.ne z hz he

/-- Nonstrict order persists up to the vertical ends. -/
theorem le (hf : f ∈ G) (hg : g ∈ G) (hx : x ∈ Ioo a b) (hfg : f x ≤ g x) :
    ∀ t ∈ Icc a b, f t ≤ g t := by
  have hm : MapsTo (fun t => (f t, g t)) (Ioo a b) {q : ℝ × ℝ | q.1 ≤ q.2} := by
    intro t ht
    exact le_of_not_gt fun hgt => hfg.not_gt (H.strict hg hf ht hgt x hx)
  have hc : ContinuousOn (fun t => (f t, g t)) (closure (Ioo a b)) := by
    rw [closure_Ioo H.lt.ne]
    exact (H.continuous f hf).prodMk (H.continuous g hg)
  have h := hm.closure_of_continuousOn hc
  rw [closure_Ioo H.lt.ne, (isClosed_le continuous_fst continuous_snd).closure_eq] at h
  exact fun _ ht => h ht

/-- An adjacent pair at a single parameter defines the same gap on the entire slab. -/
theorem slabGap (hf : f ∈ G) (hg : g ∈ G) (hx : x ∈ Ioo a b) (hfg : f x < g x)
    (hgap : ∀ k ∈ G, k x ∉ Ioo (f x) (g x)) : SlabGap a b G f g := by
  refine ⟨⟨H.lt, H.continuous f hf, H.continuous g hg,
    H.le hf hg hx hfg.le, H.strict hf hg hx hfg⟩, hf, hg, ?_⟩
  intro t ht k hk hkt
  exact hgap k hk ⟨H.strict hf hk ht hkt.1 x hx, H.strict hk hg ht hkt.2 x hx⟩

/-- In a finite family, a point between two graphs and on none of the
graphs belongs to an open gap. -/
theorem exists_slabGap (hG : G.Finite) (hx : x ∈ Ioo a b)
    (hl : ∃ f ∈ G, f x < y) (hu : ∃ g ∈ G, y < g x) (hn : ∀ f ∈ G, f x ≠ y) :
    ∃ f g, SlabGap a b G f g ∧ (x, y) ∈ openBand a b f g := by
  let V := (fun f : ℝ → ℝ => f x) '' G
  have hV : V.Finite := hG.image _
  obtain ⟨l, hlg, hly⟩ := hl
  obtain ⟨u, hug, hyu⟩ := hu
  obtain ⟨v, hv⟩ := (hV.inter_of_left (Iio y)).isCompact.exists_isGreatest
    ⟨l x, ⟨l, hlg, rfl⟩, hly⟩
  obtain ⟨w, hw⟩ := (hV.inter_of_left (Ioi y)).isCompact.exists_isLeast
    ⟨u x, ⟨u, hug, rfl⟩, hyu⟩
  obtain ⟨f, hf, rfl⟩ := hv.1.1
  obtain ⟨g, hg, rfl⟩ := hw.1.1
  have hfy : f x < y := hv.1.2
  have hyg : y < g x := hw.1.2
  refine ⟨f, g, H.slabGap hf hg hx (hfy.trans hyg) ?_, hx, hfy, hyg⟩
  intro k hk hky
  rcases (hn k hk).lt_or_gt with h | h
  · exact hky.1.not_ge (hv.2 ⟨⟨k, hk, rfl⟩, h⟩)
  · exact hky.2.not_ge (hw.2 ⟨⟨k, hk, rfl⟩, h⟩)

end IsSlab

theorem SlabGap.finite (hG : G.Finite) (a b : ℝ) :
    {p : (ℝ → ℝ) × (ℝ → ℝ) | SlabGap a b G p.1 p.2}.Finite :=
  (hG.prod hG).subset fun _ hp => ⟨hp.lower_mem, hp.upper_mem⟩

/-- Even at an endpoint no graph can have a value strictly between the two sides. -/
theorem SlabGap.closedGap (h : SlabGap a b G f g) (H : IsSlab a b G)
    (t : ℝ) (ht : t ∈ Icc a b) (k : ℝ → ℝ) (hk : k ∈ G) : k t ∉ Ioo (f t) (g t) := by
  obtain ⟨z, haz, hzb⟩ := exists_between h.lt
  have hz : z ∈ Ioo a b := ⟨haz, hzb⟩
  intro hkt
  exact h.gap z hz k hk
    ⟨lt_of_not_ge fun hl => hkt.1.not_ge (H.le hk h.lower_mem hz hl t ht),
     lt_of_not_ge fun hu => hkt.2.not_ge (H.le h.upper_mem hk hz hu t ht)⟩

namespace IsGraphBand

variable (h : IsGraphBand a b f g)
include h

theorem isOpen_openBand : IsOpen (openBand a b f g) := by
  rw [isOpen_iff_mem_nhds]
  intro p hp
  have hx : Icc a b ∈ 𝓝 p.1 := Icc_mem_nhds hp.1.1 hp.1.2
  have hf : ContinuousAt (fun q : ℝ × ℝ => f q.1) p :=
    (h.lower.continuousAt hx).comp continuousAt_fst
  have hg : ContinuousAt (fun q : ℝ × ℝ => g q.1) p :=
    (h.upper.continuousAt hx).comp continuousAt_fst
  have hv : ∀ᶠ q : ℝ × ℝ in 𝓝 p, q.1 ∈ Ioo a b :=
    continuousAt_fst.preimage_mem_nhds (isOpen_Ioo.mem_nhds hp.1)
  exact hv.and ((hf.tendsto.eventually_lt continuousAt_snd hp.2.1).and
    (continuousAt_snd.tendsto.eventually_lt hg hp.2.2))

theorem openBand_nonempty : (openBand a b f g).Nonempty := by
  obtain ⟨t, hat, htb⟩ := exists_between h.lt
  obtain ⟨z, hfz, hzg⟩ := exists_between (h.strict t ⟨hat, htb⟩)
  exact ⟨(t, z), ⟨hat, htb⟩, hfz, hzg⟩

/-- The ambient formula for the rectangle parametrization used by `project`. -/
private def liftBand (f g : ℝ → ℝ) (q : ℝ × ℝ) : ℝ × ℝ :=
  (q.1, f q.1 + q.2 * (g q.1 - f q.1))

private theorem liftBand_continuousOn :
    ContinuousOn (liftBand f g) (Icc a b ×ˢ Icc (0 : ℝ) 1) := by
  have hm : MapsTo Prod.fst (Icc a b ×ˢ Icc (0 : ℝ) 1) (Icc a b) := fun _ hp => hp.1
  have hf := h.lower.comp' continuous_fst.continuousOn hm
  have hg := h.upper.comp' continuous_fst.continuousOn hm
  exact continuous_fst.continuousOn.prodMk
    (hf.add (continuous_snd.continuousOn.mul (hg.sub hf)))

private theorem liftBand_image :
    liftBand f g '' (Ioo a b ×ˢ Ioo (0 : ℝ) 1) = openBand a b f g := by
  ext p
  constructor
  · rintro ⟨⟨t, r⟩, ⟨ht, hr⟩, rfl⟩
    have hd := sub_pos.mpr (h.strict t ht)
    refine ⟨ht, lt_add_of_pos_right _ (mul_pos hr.1 hd), ?_⟩
    change f t + r * (g t - f t) < g t
    have hh := mul_lt_mul_of_pos_right hr.2 hd
    rw [one_mul] at hh
    exact (lt_sub_iff_add_lt'.mp hh)
  · rcases p with ⟨t, z⟩
    rintro ⟨ht, hz⟩
    have hd := sub_pos.mpr (h.strict t ht)
    have hr : (z - f t) / (g t - f t) ∈ Ioo (0 : ℝ) 1 := by
      refine ⟨div_pos (sub_pos.mpr hz.1) hd, (div_lt_iff₀ hd).mpr ?_⟩
      rw [one_mul]
      exact sub_lt_sub_right hz.2 _
    refine ⟨(t, (z - f t) / (g t - f t)), ⟨ht, hr⟩, ?_⟩
    change (t, f t + (z - f t) / (g t - f t) * (g t - f t)) = (t, z)
    rw [div_mul_cancel₀ _ hd.ne', add_sub_cancel]

theorem isPreconnected_openBand : IsPreconnected (openBand a b f g) := by
  rw [← h.liftBand_image]
  exact (isPreconnected_Ioo.prod isPreconnected_Ioo).image _
    (h.liftBand_continuousOn.mono (Set.prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self))

/-- Vertical ends are limits too, including when one or both ends collapse. -/
theorem closure_openBand : closure (openBand a b f g) = Band a b f g := by
  refine Subset.antisymm (closure_minimal openBand_subset_band h.isCompact.isClosed) ?_
  have he : closure (Ioo a b ×ˢ Ioo (0 : ℝ) 1) = Icc a b ×ˢ Icc (0 : ℝ) 1 := by
    rw [closure_prod_eq, closure_Ioo h.lt.ne, closure_Ioo zero_ne_one]
  have hm : MapsTo (liftBand f g) (Ioo a b ×ˢ Ioo (0 : ℝ) 1) (openBand a b f g) :=
    fun p hp => h.liftBand_image ▸ mem_image_of_mem _ hp
  have hc := hm.closure_of_continuousOn (by rw [he]; exact h.liftBand_continuousOn)
  rw [he] at hc
  intro p hp
  obtain ⟨z, hz⟩ := h.project_surjective ⟨p, hp⟩
  have heq : liftBand f g (z.1.val, z.2.val) = p := congrArg Subtype.val hz
  rw [← heq]
  exact hc ⟨z.1.property, z.2.property⟩

theorem subset_interior_of_avoids_frontier (hd : Disjoint (openBand a b f g) (frontier S))
    (hne : (openBand a b f g ∩ S).Nonempty) : openBand a b f g ⊆ interior S := by
  have hu : openBand a b f g ⊆ interior S ∪ interior Sᶜ := by
    rw [← compl_frontier_eq_union_interior]
    exact fun _ hp => disjoint_left.mp hd hp
  have hi : Disjoint (interior S) (interior Sᶜ) :=
    disjoint_left.mpr fun _ hp hq => (interior_subset hq) (interior_subset hp)
  obtain ⟨p, hp, hpS⟩ := hne
  exact (h.isPreconnected_openBand.subset_or_subset isOpen_interior isOpen_interior hi hu).resolve_right
    fun hout => (interior_subset (hout hp)) hpS

theorem subset_closure_of_avoids_frontier (hd : Disjoint (openBand a b f g) (frontier S))
    (hne : (openBand a b f g ∩ S).Nonempty) : Band a b f g ⊆ closure S := by
  rw [← h.closure_openBand]
  exact closure_mono ((h.subset_interior_of_avoids_frontier hd hne).trans interior_subset)

end IsGraphBand

/-- A boundary represented by graphs in the family misses every open gap. -/
theorem SlabGap.disjoint_frontier (h : SlabGap a b G f g)
    (hS : ∀ p ∈ frontier S, p.1 ∈ Ioo a b → ∃ k ∈ G, k p.1 = p.2) :
    Disjoint (openBand a b f g) (frontier S) := by
  apply disjoint_left.mpr
  intro p hp hs
  obtain ⟨k, hk, he⟩ := hS p hs hp.1
  exact h.gap p.1 hp.1 k hk (he.symm ▸ hp.2)

end ANNS.Riemann
