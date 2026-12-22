module

public import ANNS.ChapterIII.FaceCell

/-! # Adding finitely many isolated points to a compact triangulated space -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 900000

open Set Function Topology ANNS.SimplicialStars
open scoped Classical
namespace ANNS.ChapterIII.Triangulations

variable {ι : Type} {X : Type} [TopologicalSpace X] {K : PreAbstractSimplicialComplex ι}

namespace Adjoin

open CWBridge FaceDisk

variable {J : Type} {Y : Type}

def left (ι J : Type) : ι ↪ ι ⊕ J := ⟨Sum.inl,Sum.inl_injective⟩

def eqLeft (s : Finset ι) (J : Type) : s ≃ s.map (left ι J) :=
  Equiv.ofBijective (fun i => ⟨Sum.inl i.val,Finset.mem_map.mpr ⟨i.val,i.property,rfl⟩⟩) (by
    constructor
    · intro i j h
      exact Subtype.ext (Sum.inl.inj (congrArg Subtype.val h))
    · intro i
      obtain ⟨j,hj,he⟩ := Finset.mem_map.mp i.property
      exact ⟨⟨_,hj⟩,Subtype.ext he⟩)

theorem read_left {s : Finset ι} (x : closedFace s) (i : ι) :
    (relabel (eqLeft s J) x).val (.inl i) = x.val i := by
  by_cases hi : i ∈ s
  · change transfer (eqLeft s J) x.val ((eqLeft s J) ⟨i,hi⟩).val = _
    simp [transfer]
  · refine ((relabel (eqLeft s J) x).property.2.1 _ ?_).trans (x.property.2.1 i hi).symm
    intro h
    obtain ⟨j,hj,e⟩ := Finset.mem_map.mp h
    exact hi (Sum.inl.inj e ▸ hj)

theorem read_right {s : Finset ι} (x : closedFace s) (i : J) :
    (relabel (eqLeft s J) x).val (.inr i) = 0 := by
  apply (relabel (eqLeft s J) x).property.2.1
  intro h
  obtain ⟨j,hj,e⟩ := Finset.mem_map.mp h
  exact Sum.inl_ne_inr e

variable (T : Triangulation X ι) (f : X → Y)

def panels : T.complex.faces ⊕ ↥((range f)ᶜ : Set Y) → Finset (ι ⊕ ↥((range f)ᶜ : Set Y))
  | .inl s => s.val.map (left ι _)
  | .inr i => {.inr i}

def source : T.complex.faces ⊕ ↥((range f)ᶜ : Set Y) → Type
  | .inl s => ↥(closedFace s.val)
  | .inr _ => Unit

instance (j : T.complex.faces ⊕ ↥((range f)ᶜ : Set Y)) : TopologicalSpace (source T f j) := by
  cases j with
  | inl s => exact inferInstanceAs (TopologicalSpace ↥(closedFace s.val))
  | inr _ => exact inferInstanceAs (TopologicalSpace Unit)

theorem compact_source (j : T.complex.faces ⊕ ↥((range f)ᶜ : Set Y)) : CompactSpace (source T f j) := by
  cases j with
  | inl s => exact isCompact_iff_compactSpace.mp (Riemann.isCompact_closedFace s.val)
  | inr _ => exact inferInstanceAs (CompactSpace Unit)

def weight : ∀ j, source T f j → (ι ⊕ ↥((range f)ᶜ : Set Y)) → ℝ
  | .inl s, x => (relabel (eqLeft s.val _) x).val
  | .inr i, _ => barycenter {.inr i}

def point : ∀ j, source T f j → Y
  | .inl s, x => f ((coords T s.property).symm x).val
  | .inr i, _ => i.val

theorem weight_range (j : T.complex.faces ⊕ ↥((range f)ᶜ : Set Y)) :
    range (weight T f j) = closedFace (panels T f j) := by
  cases j with
  | inl s =>
    let e := relabel (eqLeft s.val ↥((range f)ᶜ : Set Y))
    ext z
    constructor
    · rintro ⟨x,rfl⟩
      exact (e x).property
    intro hz
    exact ⟨e.symm ⟨z,hz⟩,congrArg Subtype.val (e.apply_symm_apply ⟨z,hz⟩)⟩
  | inr i =>
    ext z
    constructor
    · rintro ⟨x,rfl⟩
      exact barycenter_mem _ (Finset.singleton_nonempty _)
    intro hz
    exact ⟨(),single_unique (barycenter_mem _ (Finset.singleton_nonempty _)) hz⟩

theorem different (s : T.complex.faces) (i : ↥((range f)ᶜ : Set Y))
    (x : source T f (.inl s)) (y : source T f (.inr i)) :
    point T f (.inl s) x = point T f (.inr i) y ↔
      weight T f (.inl s) x = weight T f (.inr i) y := by
  constructor
  · intro e
    exact (i.property ⟨_,e⟩).elim
  intro e
  have h : (relabel (eqLeft s.val ↥((range f)ᶜ : Set Y)) x).val (.inr i) =
      (barycenter ({.inr i} : Finset (ι ⊕ ↥((range f)ᶜ : Set Y)))) (.inr i) := congrFun e (.inr i)
  simp [read_right,barycenter] at h

theorem same (hf : Injective f) :
    ∀ p q a b, point T f p a = point T f q b ↔ weight T f p a = weight T f q b := by
  rintro (s|i) (t|j) a b
  · let p := (coords T s.property).symm a
    let q := (coords T t.property).symm b
    have e : point T f (.inl s) a = point T f (.inl t) b ↔
        (a : closedFace s.val).val = (b : closedFace t.val).val := by
      change f p.val = f q.val ↔ _
      rw [hf.eq_iff,← T.homeomorph.injective.eq_iff,← Subtype.val_inj]
      change (coords T s.property p).val = (coords T t.property q).val ↔ _
      simp [p,q]
    rw [e]
    constructor
    · intro h
      funext v
      cases v with
      | inl i => exact (read_left a i).trans ((congrFun h _).trans (read_left b i).symm)
      | inr i => exact (read_right a i).trans (read_right b i).symm
    intro h
    funext v
    exact (read_left a v).symm.trans ((congrFun h (.inl v)).trans (read_left b v))
  · exact different T f s j a b
  · rw [eq_comm,eq_comm (a := weight T f _ _)]
    exact different T f t i b a
  · constructor
    · intro h
      have e : i = j := Subtype.ext h
      subst j
      rfl
    intro h
    have hi : weight T f (.inr i) a ∈ closedFace {.inr i} :=
      barycenter_mem _ (Finset.singleton_nonempty _)
    have hj : weight T f (.inr j) b ∈ closedFace {.inr j} :=
      barycenter_mem _ (Finset.singleton_nonempty _)
    rw [h] at hi
    have e := Sum.inr.inj (Finset.singleton_injective ((Carried.single hi).unique (Carried.single hj)))
    exact congrArg Subtype.val e

end Adjoin

open Adjoin CWBridge FaceDisk

theorem finite_complement [CompactSpace X] {Y : Type} [TopologicalSpace Y] [T2Space Y]
    (ht : Triangulable X) {f : X → Y} (hc : Continuous f) (hf : Injective f)
    (hq : ((range f)ᶜ).Finite) : Triangulable Y := by
  obtain ⟨ι,⟨T⟩⟩ := ht
  let := T.finite_faces
  let := hq.to_subtype
  let := compact_source T f
  refine ⟨_,⟨Riemann.triangulationOfCompactPanels (D := source T f)
    (panels T f) (weight T f) ?_ (weight_range T f) (point T f) ?_ ?_ (same T f hf)⟩⟩
  · rintro (s|i)
    · exact continuous_subtypeVal.comp (relabel (eqLeft s.val _)).continuous
    exact continuous_const
  · rintro (s|i)
    · exact hc.comp (continuous_subtypeVal.comp (coords T s.property).symm.continuous)
    exact continuous_const
  intro y
  by_cases h : y ∈ range f
  · obtain ⟨x,rfl⟩ := h
    obtain ⟨s,hs,hx⟩ := (T.homeomorph x).property
    refine ⟨.inl ⟨s,hs⟩,coords T hs ⟨x,hx⟩,?_⟩
    exact congrArg (fun p => f p.val) ((coords T hs).symm_apply_apply ⟨x,hx⟩)
  exact ⟨.inr ⟨y,h⟩,(),rfl⟩

end ANNS.ChapterIII.Triangulations
