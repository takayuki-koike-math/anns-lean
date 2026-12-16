module

public import ANNS.ChapterIII.RelationCoordinates

/-! # ANNS III.1.37. Uniform generation (135) and epimorphisms, via II.3.58 -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
namespace ANNS.ChapterIII.Coherence
open ChapterII.SheafModules
open Oka.SiteSections

variable {X : Type} [TopologicalSpace X] {R : RingSheaf X}
    {M : SheafOfModules.{0} R} {U V W : Opens X} {x : X} {I : Type}

open Slice
open Oka.Transfer (rst)
variable [Fintype I]

theorem spans_iff_over (s : I → Sec M U) :
    Spans M s ↔
    ∀ (D : Over U) (t : Sec M D.left) (x : X), x ∈ D.left →
      ∃ (T : Over U) (j : T ⟶ D), x ∈ T.left ∧
        ∃ a : I → Coeff R T.left, (∑ i, a i • rst M T.hom.le (s i)) = rst M j.left.le t := by
  rw [spans_iff_local]
  constructor
  · intro h D t x hx
    obtain ⟨W,j,i,hx,a,e⟩ := h D.left D.hom.le t x hx
    exact ⟨Over.mk (homOfLE i),Over.homMk (homOfLE j),hx,a,e⟩
  · intro h W i t x hx
    obtain ⟨T,j,ht,a,e⟩ := h (Over.mk (homOfLE i)) t x hx
    exact ⟨T.left,j.left.le,T.hom.le,ht,a,e⟩

theorem rst_restrictedSection {D : Opens U} (j : D ≤ ⊤) (t : Sec M U) :
    rst (restricted M U) j (restrictedSection M t) = rst M (up D).hom.le t :=
  Oka.Transfer.rst_rst M (inc j).left.le (up (⊤ : Opens U)).hom.le t

theorem spans_iff_restricted (s : I → Sec M U) :
    Spans M s ↔ Spans (restricted M U) (fun i ↦ restrictedSection M (s i)) := by
  rw [spans_iff_over,spans_iff_local]
  constructor
  · intro h D _ t p hp
    obtain ⟨T,j,ht,a,e⟩ := h (up D) t p ((mem_up p).mpr hp)
    obtain ⟨W,rfl⟩ := every_object T
    obtain ⟨k,rfl⟩ := every_arrow j
    refine ⟨W,k,le_top,(mem_up p).mp ht,a,?_⟩
    simp only [rst_restrictedSection]
    exact e
  · intro h D
    obtain ⟨W,rfl⟩ := every_object D
    intro t x hx
    let p : U := ⟨x,(up W).hom.le hx⟩
    obtain ⟨T,j,k,hp,a,e⟩ := h W le_top t p ((mem_up p).mp hx)
    refine ⟨up T,inc j,(mem_up p).mpr hp,a,?_⟩
    simp only [rst_restrictedSection] at e
    exact e

/-- Epimorphism of sheaves, with no requirement on lifts over a fixed open. -/
theorem spans_iff_epi (s : I → Sec M U) : Spans M s ↔ Epi (columns M s) := by
  rw [spans_iff_restricted,spans_iff]
  have e : Epi (columns M s) ↔ Epi ((realize R U).map (columns M s)) :=
    ⟨fun _ ↦ inferInstance,fun _ ↦ (realize R U).epi_of_epi_map inferInstance⟩
  rw [e,epi_iff_surjective_stalkMap (X := TopCat.of ↥U)]
  constructor
  · intro h p z
    obtain ⟨a,ha⟩ := h p trivial z
    exact ⟨freeStalk R p I a,(columnAt_vector s p a).trans ha⟩
  · intro h p _ z
    obtain ⟨v,hv⟩ := h p z
    obtain ⟨a,rfl⟩ := (freeStalk R p I).surjective v
    exact ⟨a,(columnAt_vector s p a).symm.trans hv⟩

theorem spans_iff_local_lifts (s : I → Sec M U) :
    Epi (columns M s) ↔ ∀ (W : Opens X) (_ : W ≤ U) (t : Sec M W) (x : X), x ∈ W →
      ∃ (T : Opens X) (j : T ≤ W) (i : T ≤ U), x ∈ T ∧
        ∃ a : I → Coeff R T, (∑ l, a l • rst M i (s l)) = rst M j t :=
  (spans_iff_epi s).symm.trans (spans_iff_local s)

end ANNS.ChapterIII.Coherence

namespace ANNS.ChapterIII
open Coherence
variable {X : Type} [TopologicalSpace X] {R : RingSheaf X}
    {M : SheafOfModules.{0} R} {U : Opens X}

/-- ANNS v1.2, p.385, equation (135) for any finite tuple of relations. -/
theorem remark_1_37 {q r : ℕ} (s : Fin q → Sec M U) {V : Opens U}
    (σ : Fin r → Sec (Relations M s) V) :
    (∀ (x : U) (h : x ∈ V) (t : fiber (Relations M s) x),
      ∃ b : Fin r → ringAt (Slice.ring R U) x,
        ∑ j, b j • germ (Relations M s) h (σ j) = t) ↔
      Epi (columns (Relations M s) σ) :=
  (spans_iff σ).symm.trans (spans_iff_epi σ)

end ANNS.ChapterIII
