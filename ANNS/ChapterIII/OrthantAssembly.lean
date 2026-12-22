module

public import ANNS.ChapterIII.OrthantPanels

/-! # A triangulation off an induced subcomplex, compatible with the old faces -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 900000

open Set Function Topology ANNS.SimplicialStars
open scoped Classical
namespace ANNS.ChapterIII.Triangulations

variable {ι : Type} {X : Type} [TopologicalSpace X] {K : PreAbstractSimplicialComplex ι}

namespace Orthant

open Prism

variable {D : Set ι} {t r : Finset ι} {x y : ι → ℝ}


variable [LinearOrder ι] {s u : Finset (Label ι)} {w z : Label ι → ℝ}

variable (T : Triangulation X ι) (D : Set ι) {U : Triangulation (Part T D) (Label ι)}

theorem support (h : ∀ p z, (U.homeomorph (point T D p z)).val = z.val)
    {x : Part T D} {i : ι} (hx : Carried (U.homeomorph x).val s) :
    0 < (T.homeomorph x.val).val i ↔ 0 < raw D s (U.homeomorph x).val i := by
  obtain ⟨p,z,rfl⟩ := covers T D x
  rw [h] at hx ⊢
  rw [point_value,raw_subset D (hx.mono z.property) hx.1,project]
  exact div_pos_iff_of_pos_right (total_pos p.property.1 (old_above T D p) z.property)

theorem compatible (h : ∀ p z, (U.homeomorph (point T D p z)).val = z.val)
    {x y : Part T D} (hx : Carried (U.homeomorph x).val s)
    (hy : Carried (U.homeomorph y).val s) (i : ι) (hi : 0 < (T.homeomorph x.val).val i) :
    0 < (T.homeomorph y.val).val i :=
  (support T D h hy).mpr (raw_positive D hx hy i ((support T D h hx).mp hi))

theorem shared (h : ∀ p z, (U.homeomorph (point T D p z)).val = z.val)
    {x y : Part T D} (he : Shared U x y) : Shared T x.val y.val := by
  obtain ⟨s,hx,hy⟩ := he
  obtain ⟨t,_,ht⟩ := exists_face (T.homeomorph x.val).property
  obtain ⟨r,_,hr⟩ := exists_face (T.homeomorph y.val).property
  have hrt : r ⊆ t := fun i hi => by_contra fun hn =>
    (compatible T D h hy hx i (hr.2 i hi)).ne' (ht.1.2.1 i hn)
  exact ⟨t,ht,closedFace_mono hrt hr.1,fun i hi => compatible T D h hx hy i (ht.2 i hi)⟩

theorem assemble [T2Space X] :
    ∃ U : Triangulation (Part T D) (Label ι), ∀ {x y}, Shared U x y → Shared T x.val y.val := by
  let A : Panels T D → Type := fun p => ↥(closedFace p.val)
  let _ : ∀ p, CompactSpace (A p) :=
    fun p => isCompact_iff_compactSpace.mp (Riemann.isCompact_closedFace p.val)
  have he (p q : Panels T D) (z : A p) (w : A q) :
      point T D p z = point T D q w ↔ z.val = w.val := by
    rw [← (Subtype.val_injective.comp (T.homeomorph.injective.comp
      (Subtype.val_injective (p := fun x => x ∈ Part T D)))).eq_iff]
    change (T.homeomorph (point T D p z).val).val = (T.homeomorph (point T D q w).val).val ↔ _
    rw [point_value,point_value]
    exact projected_unique p.property.1 q.property.1 (old_above T D p) (old_above T D q)
      z.property w.property
  obtain ⟨U,_,hu⟩ := PanelGluing.assemble (D := A) (fun p => p.val)
    (fun _ => Subtype.val) (fun _ => continuous_subtypeVal) (fun _ => Subtype.range_coe)
    (point T D) (continuous_point T D) (locally_finite T D) (covers T D) he
  exact ⟨U,fun he => shared T D hu he⟩

end Orthant
end ANNS.ChapterIII.Triangulations
