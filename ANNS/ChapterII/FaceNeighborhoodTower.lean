module

public import ANNS.ChapterII.FaceNeighborhoodLeray

/-! # ANNS II.3.118. Nested good covers and common intermediate deformation retracts. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite

namespace ANNS.ChapterII.FaceNeighborhood

open SimplicialStars Set Topology Filter
open OrderedCech OrderedCech.Comparison OrderedCech.TopologicalComparison
open scoped Classical
universe u v
variable {X : TopCat.{u}} {ι : Type v} {Z : Set X} {κ : Type u}
    (T : Triangulation X ι)
open Comparison.Trace
attribute [local instance] OrderedCech.has_ext
variable {F : AbSheaf X}


include T in
theorem finite_leray (hZ : IsCompact Z) (hr : Rigid F) : Along.definition_3_111 Z F := by
  intro I _ B h
  obtain ⟨P,r,_⟩ := refine_good T hZ B h (fun _ ↦ ⊤) (fun _ ↦ trivial)
  exact ⟨P.J,P.finite,P.U,P.covers,⟨r⟩,P.on_union T hr⟩

include T in
theorem constant_leray (hZ : IsCompact Z) (G : Type u) [AddCommGroup G] :
    Along.definition_3_111 Z (GX X G) :=
  finite_leray T hZ (rigid_constant G)

structure Tower {X : TopCat.{u}} (Z : Set X) where
  P : ℕ → GoodFamily Z
  below : ∀ n, (P (n+1)).Below (P n)
  cofinal : GoodFamily.Cofinal P

structure WithRetracts {X : TopCat.{u}} (Z : Set X) extends Tower Z where
  V : ℕ → Opens X
  retract : ∀ n, StrongRetraction Z (V n)
  upper : ∀ n, V n ≤ (P n).area
  lower : ∀ n, closure ((P (n+1)).area : Set X) ⊆ (V n : Set X)

include T in
theorem tower_exists (hZ : IsCompact Z) : Nonempty (Tower Z) := by
  obtain ⟨P,hp,_,hc⟩ := good_sequence T hZ (fun _ ↦ ⊤) (fun _ _ _ ↦ trivial)
  exact ⟨⟨P,hp,hc⟩⟩

theorem with_retracts (hZ : IsCompact Z) (hs : IsSubcomplex T Z) :
    Nonempty (WithRetracts Z) := by
  choose V hv hr using fun P : GoodFamily Z ↦
    subcomplex_retraction T hs (P.area.isOpen.mem_nhdsSet.mpr P.covers)
  obtain ⟨P,hp,hcl,hc⟩ := good_sequence T hZ V (fun P ↦ (hr P).some.subset)
  exact ⟨⟨⟨P,hp,hc⟩,fun n ↦ V (P n),fun n ↦ (hr (P n)).some,
    fun n ↦ hv (P n),hcl⟩⟩

namespace Tower

variable (D : Tower Z) (hr : Rigid F)

def stages (n : ℕ) := (D.P n).stage T hr

theorem smaller (n : ℕ) :
    Along.Smaller (D.stages T hr (n+1)) (D.stages T hr n) := by
  obtain ⟨r,h⟩ := D.below n
  exact ⟨(D.P (n+1)).compact_area,(D.below n).closure_subset,
    r,fun j ↦ ⟨(D.P (n+1)).compact j,h j⟩⟩

theorem cover_cofinal : Along.CoverCofinal (D.stages T hr) :=
  fun B h ↦ D.cofinal B h

theorem antitone : Antitone (fun n ↦ (D.P n).area) :=
  antitone_nat_of_succ_le fun n _ hx ↦ (D.below n).closure_subset (subset_closure hx)

theorem small {W : Opens X} (hw : Z ⊆ (W : Set X)) : ∃ n, (D.P n).area ≤ W := by
  obtain ⟨m,⟨r⟩⟩ := D.cofinal (fun _ : PUnit.{u+1} ↦ W)
    (fun _ hx ↦ Opens.mem_iSup.mpr ⟨PUnit.unit,hw hx⟩)
  exact ⟨m,iSup_le fun j ↦ r.le j⟩

end Tower

end ANNS.ChapterII.FaceNeighborhood
