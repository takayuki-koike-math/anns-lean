module

public import ANNS.ChapterIII.LabelDescent
public import ANNS.ChapterIII.WeierstrassFinitePatch
public import ANNS.ChapterIII.WeierstrassGluing

/-! # ANNS III.2.55. Gluing with different local vertex types

An injection of vertex labels extends barycentric coordinates by zero.
Relabeling each piece in this way preserves its open simplices, so the
gluing criterion can compare the extended coordinates in a common space.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1200000

open Set Function Topology ANNS.SimplicialStars
open scoped Classical
namespace ANNS.ChapterIII.Triangulations.WeierstrassLift.Relative

section Relabel

variable {ι Λ : Type}

def extendWeight (e : ι ↪ Λ) (w : ι → ℝ) (l : Λ) : ℝ :=
  if h : l ∈ range e then w h.choose else 0

theorem extendWeight_apply (e : ι ↪ Λ) (w : ι → ℝ) (i : ι) :
    extendWeight e w (e i) = w i := by
  have hi : e i ∈ range e := ⟨i,rfl⟩
  rw [extendWeight,dite_eq_left hi]
  exact congrArg w (e.injective hi.choose_spec)

theorem extendWeight_zero (e : ι ↪ Λ) (w : ι → ℝ) {l : Λ} (hl : l ∉ range e) :
    extendWeight e w l = 0 := by
  rw [extendWeight,dite_eq_right hl]

theorem extendWeight_injective (e : ι ↪ Λ) : Injective (extendWeight e) := by
  intro w z he
  funext i
  rw [← extendWeight_apply e w i,he,extendWeight_apply]

theorem push_eq_extendWeight (e : ι ↪ Λ) {s : Finset ι} {w : ι → ℝ}
    (hw : w ∈ closedFace s) : Descent.push e s w = extendWeight e w := by
  funext l
  by_cases hl : l ∈ range e
  · obtain ⟨i,rfl⟩ := hl
    rw [extendWeight_apply]
    by_cases hi : i ∈ s
    · exact Descent.push_value e.injective.injOn hi
    rw [hw.2.1 i hi]
    apply Descent.push_off
    intro h
    obtain ⟨j,hj,hji⟩ := Finset.mem_image.mp h
    exact hi (e.injective hji ▸ hj)
  rw [extendWeight_zero e w hl]
  apply Descent.push_off
  intro h
  obtain ⟨i,_,he⟩ := Finset.mem_image.mp h
  exact hl ⟨i,he⟩

/-- Change the ambient vertex type while retaining compatibility with all marked sets. -/
theorem relabel_cells {X : Type} [TopologicalSpace X] [T2Space X]
    (T : Triangulation X ι) (e : ι ↪ Λ) :
    ∃ U : Triangulation X Λ,
      (∀ x, (U.homeomorph x).val = extendWeight e (T.homeomorph x).val) ∧
      ∀ S : Set X, OnFaces T S → OnFaces U S := by
  let : WeaklyLocallyCompactSpace X := by
    constructor
    intro x
    obtain ⟨s,hs⟩ := core_near T x
    exact ⟨_,core_compact T s,hs⟩
  have hc : Descent.Criterion T id e := by
    refine ⟨fun _ _ => e.injective.injOn,?_⟩
    intro x y s t hx hy
    rw [push_eq_extendWeight e hx.1,push_eq_extendWeight e hy.1]
    change x = y ↔ _
    constructor
    · rintro rfl
      rfl
    intro he
    exact T.homeomorph.injective (Subtype.ext (extendWeight_injective e he))
  obtain ⟨U,hu⟩ := hc.descend isProperMap_id Function.surjective_id
  refine ⟨U,?_,?_⟩
  · intro x
    obtain ⟨s,_,hs⟩ := exists_face (T.homeomorph x).property
    exact (hu x s hs).trans (push_eq_extendWeight e hs.1)
  intro S hS
  refine ⟨hS.closed,?_⟩
  rintro x y ⟨s,hx,hy⟩
  obtain ⟨t,_,ht⟩ := exists_face (T.homeomorph x).property
  obtain ⟨v,_,hv⟩ := exists_face (T.homeomorph y).property
  have he : t.image e = v.image e :=
    ((hc.carried hu ht).unique hx).trans (hy.unique (hc.carried hu hv))
  have mem (a : Finset ι) (i : ι) : e i ∈ a.image e ↔ i ∈ a := by
    constructor
    · intro h
      obtain ⟨j,hj,hji⟩ := Finset.mem_image.mp h
      exact e.injective hji ▸ hj
    exact fun hi => Finset.mem_image.mpr ⟨i,hi,rfl⟩
  have eq : t = v := by
    ext i
    rw [← mem t i,he,mem v i]
  subst v
  exact hS.shared (show Shared T x y from ⟨t,ht,hv⟩)

end Relabel

theorem glue_labels {X J Λ : Type} [TopologicalSpace X] [T2Space X]
    {K : J → Set X} {ι : J → Type}
    (hl : LocallyFinite K) (hc : ∀ x, ∃ j, x ∈ K j) (hk : ∀ j, IsClosed (K j))
    (T : ∀ j, Triangulation (K j) (ι j)) (e : ∀ j, ι j ↪ Λ)
    (align : ∀ j k (x : K j) (y : K k), x.val = y.val ↔
      extendWeight (e j) ((T j).homeomorph x).val =
        extendWeight (e k) ((T k).homeomorph y).val) :
    ∃ U : Triangulation X Λ,
      (∀ j (x : K j), (U.homeomorph x.val).val =
        extendWeight (e j) ((T j).homeomorph x).val) ∧
      ∀ S : Set X, (∀ j, OnFaces (T j) (Subtype.val ⁻¹' S)) → OnFaces U S := by
  choose V hV hF using fun j => relabel_cells (T j) (e j)
  have agree (j k : J) (x : K j) (y : K k) : x.val = y.val ↔
      ((V j).homeomorph x).val = ((V k).homeomorph y).val := by
    rw [hV j x,hV k y]
    exact align j k x y
  obtain ⟨U,hU,hS⟩ := glue_cells hl hc hk V agree
  exact ⟨U,fun j x => (hU j x).trans (hV j x),
    fun S hs => hS S (fun j => hF j _ (hs j))⟩

end ANNS.ChapterIII.Triangulations.WeierstrassLift.Relative
