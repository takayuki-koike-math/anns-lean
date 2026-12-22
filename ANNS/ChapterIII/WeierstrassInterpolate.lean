module

public import ANNS.ChapterIII.NestedPanels
public import ANNS.ChapterIII.FiniteFaceSheets
public import ANNS.ChapterIII.EmbeddedArrangements

/-! # Heights on the vertices of a barycentric subdivision

Sample the ordered functions at the barycenters of the original faces.
For a given point, equality of two heights is detected by equality of the
samples at all vertices with positive barycentric coordinate.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1200000

open Set Topology ANNS.SimplicialStars
open scoped Classical
namespace ANNS.ChapterIII.Triangulations.WeierstrassLift

variable {X ι : Type} [TopologicalSpace X] [T2Space X] {n : ℕ} {g : Fin n → X → ℝ}

/-- All active vertices lie in the original closed simplex. The barycenter
of the largest face of the flag lies in the same open simplex as the point. -/
theorem interpolate (T : Triangulation X ι) (mg : ∀ x, Monotone (fun i => g i x))
    (he : ∀ i j, OnFaces T {x | g i x = g j x}) :
    ∃ (U : Triangulation X (Finset ι)) (G : Fin n → Finset ι → ℝ),
      (∀ {x y}, Shared U x y → Shared T x y) ∧ (∀ s, Monotone (fun i => G i s)) ∧
      ∀ x i j, g i x = g j x ↔ ∀ s, 0 < (U.homeomorph x).val s → G i s = G j s := by
  obtain ⟨U,hu⟩ := Nested.subdivision T
  let G (i : Fin n) (s : Finset ι) :=
    if hs : s ∈ T.complex.faces then g i (FiniteLift.center T ⟨s,hs⟩) else 0
  have val (i : Fin n) (s : Finset ι) (hs : s ∈ T.complex.faces) :
      G i s = g i (FiniteLift.center T ⟨s,hs⟩) := by simp only [G,dite_eq_left hs]
  refine ⟨U,G,fun h => hu.shared h,?_,?_⟩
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
