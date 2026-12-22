module

public import ANNS.ChapterIII.WeierstrassTrackedMove

/-! # Closed subcomplex restriction and heights on flags -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1500000

open scoped Classical
open Set Topology Filter ANNS.SimplicialStars
namespace ANNS.ChapterIII.Triangulations.WeierstrassLift

variable {E X Y ι : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace X] [TopologicalSpace Y] {n : ℕ} {g : Fin n → X → ℝ}

theorem Tracked.restrict [T2Space X] {T : Triangulation X ι} {f : X → E} {e : Y → X}
    (ht : Tracked T f) (he : IsEmbedding e) (hm : OnFaces T (range e)) :
    ∃ U : Triangulation Y ι, Tracked U (f ∘ e) ∧
      ∀ {x y}, Shared U x y → Shared T (e x) (e y) := by
  obtain ⟨U,_,hu⟩ := hm.induce_embedding he
  refine ⟨U,?_,?_⟩
  · intro D G _ _ _ _ _ d p hp h i
    simp_rw [hu]
    exact ht D G d (e ∘ p) (he.continuous.comp hp) h i
  rintro x y ⟨s,hx,hy⟩
  rw [hu] at hx hy
  exact ⟨s,hx,hy⟩

def Tracks (f : X → E) (g : Fin n → X → ℝ) : Prop :=
  ∀ (D G : Type) [TopologicalSpace D] [CompactSpace D] [NormedAddCommGroup G] [NormedSpace ℝ G]
    [FiniteDimensional ℝ G] (a : D → G) (x : D → X), Continuous x →
      Known a (f ∘ x) → ∀ i, Known a (fun t => g i (x t))

theorem tracked_interpolate [T2Space X] {T : Triangulation X ι} {f : X → E} (ht : Tracked T f) (mg : ∀ x, Monotone (fun i => g i x))
    (he : ∀ i j, OnFaces T {x | g i x = g j x}) :
    ∃ (U : Triangulation X (Finset ι)) (G : Fin n → Finset ι → ℝ),
      Tracked U f ∧ (∀ {x y}, Shared U x y → Shared T x y) ∧ (∀ s, Monotone (fun i => G i s)) ∧
      ∀ x i j, g i x = g j x ↔ ∀ s, 0 < (U.homeomorph x).val s → G i s = G j s := by
  obtain ⟨U,hu⟩ := Nested.subdivision T
  let G (i : Fin n) (s : Finset ι) :=
    if hs : s ∈ T.complex.faces then g i (FiniteLift.center T ⟨s,hs⟩) else 0
  have val (i : Fin n) (s : Finset ι) (hs : s ∈ T.complex.faces) :
      G i s = g i (FiniteLift.center T ⟨s,hs⟩) := by simp only [G,dite_eq_left hs]
  refine ⟨U,G,ht.subdivision hu,fun h => hu.shared h,?_,?_⟩
  · intro s i j hij
    change G i s ≤ G j s
    by_cases hs : s ∈ T.complex.faces
    · rw [val i s hs,val j s hs]
      exact mg (FiniteLift.center T ⟨s,hs⟩) hij
    simp only [G,dite_eq_right hs,le_refl]
  intro x i j
  obtain ⟨σ,_,hx⟩ := exists_face (U.homeomorph x).property
  have hc := (hu x σ hx).1
  obtain ⟨t,ht,hl⟩ := hc.top hx.nonempty
  have htop := Motion.top_face hu hx ht hl
  have hm := htop.mem (T.homeomorph x).property
  constructor
  · intro eq s hs
    have hsσ : s ∈ σ := Classical.byContradiction fun hn => hs.ne' (hx.1.2.1 s hn)
    have hs' := (T.complex.isRelLowerSet_faces hm).2 (hl s hsσ) (hc.ne _ hsσ)
    rw [val i s hs',val j s hs']
    have hp : FiniteLift.center T ⟨s,hs'⟩ ∈ CWBridge.patch T t :=
      closedFace_mono (hl s hsσ) (FiniteLift.center_mem (T := T) ⟨s,hs'⟩).1
    exact (he i j).patch_subset htop eq hp
  intro eq
  have h := eq t (hx.2 t ht)
  rw [val i t hm,val j t hm] at h
  exact (he i j).shared (x := FiniteLift.center T ⟨t,hm⟩) (y := x)
    ⟨t,FiniteLift.center_mem (T := T) ⟨t,hm⟩,htop⟩ h

end ANNS.ChapterIII.Triangulations.WeierstrassLift
