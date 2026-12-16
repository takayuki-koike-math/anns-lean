module

public import ANNS.ChapterII.CompactFrechetFinite

/-! # II.3.118. Cohomology of the center as a countable inductive limit

Any cover-cofinal sequence works. The existence theorem produces such
a sequence from the finite Leray refinement hypothesis in the locally
compact metrizable setting of the remark.
-/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1100000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite

namespace ANNS.ChapterII.OrderedCech.Comparison.FrechetCech

universe u

variable {X : TopCat.{u}} {ι κ : Type u} {n : ℕ}
open ANNS.NonnegativeCohomology


namespace Sequence

variable {Z : Set X} {F : AbSheaf X} [SectionSpaces F]
    (P : ℕ → Along.Stage Z F) (h : ∀ m, Along.Smaller (P (m+1)) (P m)) (n : ℕ)

theorem center_zero [Trace.PointSeparated Z] (hZ : IsCompact Z) (hc : Along.CoverCofinal P)
    (i : ℕ) (x : term P n i) (hx : centerLeg P n i x = 0) :
    ∃ j hij, transition P h n i j hij x = 0 := by
  have := (P i).finite
  obtain ⟨J,_,U,hu,r,e⟩ := vanish hZ (P i).covers (cechEquiv F _ n x) hx
  obtain ⟨m,⟨s⟩⟩ := hc U hu
  let j := max i m
  have hi : i ≤ j := le_max_left _ _
  let t := s.comp (exists_refinement P h m j (le_max_right _ _)).some
  let p := (exists_refinement P h i j hi).some
  refine ⟨j,hi,(cechEquiv F _ n).injective ?_⟩
  change cechEquiv F _ n (pullQ F p n x) = _
  rw [cechEquiv_pull,independent F.obj p (r.comp t),onH_comp,ConcreteCategory.comp_apply,
    e,map_zero,map_zero]

theorem center_onto [Trace.PointSeparated Z] (hZ : IsCompact Z) (hc : Along.CoverCofinal P)
    (z : Hs (Trace.inv Z F) n) : ∃ i x, centerLeg P n i x = z := by
  obtain ⟨J,_,U,hu,a,rfl⟩ := lift_finite (Z := Z) (F := F) hZ z
  obtain ⟨i,⟨r⟩⟩ := hc U hu
  let e := cechEquiv F (P i).family n
  refine ⟨i,e.symm (onH F.obj r n a),?_⟩
  change kappa _ n ((Trace.tr_cover_iff Z (P i).family).mpr (P i).covers)
    (Trace.onCoh Z F _ n (e (e.symm _))) = _
  rw [e.apply_symm_apply,Trace.onCoh_pull]
  exact kappa_refine (Trace.refine Z r) _ _ _

theorem center_bijective [Trace.PointSeparated Z] (hZ : IsCompact Z) (hc : Along.CoverCofinal P) :
    Function.Bijective (toCenter P h n) :=
  (comparison_iff P h n).mpr ⟨center_zero P h n hZ hc,center_onto P n hZ hc⟩

def centerEquiv [Trace.PointSeparated Z] (hZ : IsCompact Z) (hc : Along.CoverCofinal P) :
    Limit P h n ≃+ Hs (Trace.inv Z F) n :=
  AddEquiv.ofBijective (toCenter P h n) (center_bijective P h n hZ hc)

theorem remark_3_118_comparison [MetrizableSpace X] [LocallyCompactSpace X]
    (hZ : IsCompact Z) (hl : Along.definition_3_111 Z F) :
    ∃ (D : ℕ → Along.Stage Z F) (hs : ∀ m, Along.Smaller (D (m+1)) (D m)),
      Along.CoverCofinal D ∧ (∀ V : Opens X, Z ⊆ (V : Set X) → ∃ i, (D i).area ≤ V) ∧
      ∀ q, Function.Bijective (toCenter D hs q) := by
  obtain ⟨D,hs,hc⟩ := Along.cover_cofinal_sequence hZ hl
  exact ⟨D,hs,hc,hc.area,fun q ↦ center_bijective D hs q hZ hc⟩

end Sequence

end ANNS.ChapterII.OrderedCech.Comparison.FrechetCech
