module

public import ANNS.Riemann.ArcCut

/-! # Finite families of continuous graph arcs with finite pairwise intersections -/

@[expose] public section
noncomputable section
namespace ANNS.Riemann
open Set

def graphOn (a b : ℝ) (f : ℝ → ℝ) : Set (ℝ × ℝ) :=
  {z | z.1 ∈ Icc a b ∧ z.2 = f z.1}

def IsGraphSegment (L : Set (ℝ × ℝ)) : Prop :=
  ∃ (a b : ℝ) (f : ℝ → ℝ), a < b ∧ ContinuousOn f (Icc a b) ∧ L = graphOn a b f

structure Drawing (S : Set (ℝ × ℝ)) where
  arcs : Set (Set (ℝ × ℝ))
  points : Set (ℝ × ℝ)
  finite : arcs.Finite
  finite_points : points.Finite
  graph : ∀ L ∈ arcs, IsGraphSegment L
  meet : ∀ L ∈ arcs, ∀ M ∈ arcs, L ≠ M → (L ∩ M).Finite
  cover : (⋃₀ arcs) ∪ points = S

theorem IsGraphArc.isGraphSegment {f g : ℝ → ℝ} {a b : ℝ} (h : IsGraphArc f g a b) :
    IsGraphSegment ((fun t => (f t, g t)) '' Icc a b) := by
  classical
  obtain ⟨G, hG, hgraph⟩ := h.graph
  let F := fun x => if hx : x ∈ uIcc (f a) (f b) then G ⟨x, hx⟩ else 0
  have he : f a ≠ f b := by
    have ha := left_mem_Icc.mpr h.lt.le
    have hb := right_mem_Icc.mpr h.lt.le
    exact h.strict.elim (fun hm => (hm ha hb h.lt).ne)
      (fun hm => (hm ha hb h.lt).ne')
  refine ⟨min (f a) (f b), max (f a) (f b), F, min_lt_max.mpr he, ?_, ?_⟩
  · rw [continuousOn_iff_continuous_domRestrict]
    have eq : (uIcc (f a) (f b)).domRestrict F = G := by
      funext x
      simp only [Set.domRestrict, F, dite_eq_left x.property]
    change Continuous ((uIcc (f a) (f b)).domRestrict F)
    rw [eq]
    exact hG
  · rw [hgraph]
    ext ⟨x,y⟩
    constructor
    · rintro ⟨p, e⟩
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
      refine ⟨p.property, ?_⟩
      change G p = F p
      simp only [F, dite_eq_left p.property]
    · rintro ⟨hx, hy⟩
      refine ⟨⟨x,hx⟩,Prod.ext rfl ?_⟩
      change y = F x at hy
      change G ⟨x,hx⟩ = y
      rw [hy]
      change x ∈ uIcc (f a) (f b) at hx
      simp only [F, dite_eq_left hx]

namespace Drawing
variable {S : Set (ℝ × ℝ)}

theorem arc_subset (d : Drawing S) {L} (h : L ∈ d.arcs) : L ⊆ S :=
  fun _ hx => d.cover ▸ (show _ ∈ (⋃₀ d.arcs) ∪ d.points from .inl ⟨L,h,hx⟩)

def combine {ι : Type*} [Finite ι] {T : ι → Set (ℝ × ℝ)}
    (d : ∀ i, Drawing (T i)) (hd : ∀ i j, i ≠ j → (T i ∩ T j).Finite) :
    Drawing (⋃ i, T i) where
  arcs := ⋃ i, (d i).arcs
  points := ⋃ i, (d i).points
  finite := finite_iUnion fun i => (d i).finite
  finite_points := finite_iUnion fun i => (d i).finite_points
  graph L h := by
    obtain ⟨i, hi⟩ := mem_iUnion.mp h
    exact (d i).graph L hi
  meet L hL M hM hne := by
    obtain ⟨i, hi⟩ := mem_iUnion.mp hL
    obtain ⟨j, hj⟩ := mem_iUnion.mp hM
    by_cases h : i = j
    · subst j; exact (d i).meet L hi M hj hne
    exact (hd i j h).subset (inter_subset_inter ((d i).arc_subset hi) ((d j).arc_subset hj))
  cover := by
    ext z
    constructor
    · rintro (⟨L,hL,hz⟩ | hz)
      · obtain ⟨i,hi⟩ := mem_iUnion.mp hL
        exact mem_iUnion.mpr ⟨i,(d i).arc_subset hi hz⟩
      · obtain ⟨i,hi⟩ := mem_iUnion.mp hz
        exact mem_iUnion.mpr ⟨i, by rw [← (d i).cover]; exact Or.inr hi⟩
    · intro h
      obtain ⟨i,hi⟩ := mem_iUnion.mp h
      rw [← (d i).cover] at hi
      rcases hi with ⟨L,hL,hz⟩ | hz
      · exact Or.inl ⟨L,mem_iUnion.mpr ⟨i,hL⟩,hz⟩
      · exact Or.inr (mem_iUnion.mpr ⟨i,hz⟩)

end Drawing
end ANNS.Riemann
