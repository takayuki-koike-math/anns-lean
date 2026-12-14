module

public import ANNS.ChapterI.SimplicialOpenPresheaf
public import ANNS.ChapterI.CechSimplicialAugmentation
public import ANNS.ChapterI.SimplicialCochainIso
public import ANNS.ChapterI.LinearOpenPresheafEquiv

/-! # Exact Cech rows for actual localized simplicial cochains

The rows are identified with the already proved Cech-simplicial rows.
This does not require local contractibility or a finite cover.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
open Set Function CategoryTheory TopologicalSpace
open scoped Simplicial BigOperators

namespace ANNS.SimplicialOpen
open SimplicialCochains

universe u v
variable {M : Type u} [TopologicalSpace M] {X : SSet.{u}}
    (z : X ⟶ SmallSingular.singular M) {κ : Type v} (U : κ → Opens M)

def cechEquiv (q p : ℕ) : (presheaf z q).Cochain U p ≃ₗ[ℂ]
    CechSimplicial.Cochain (localized z ∘ U) ℂ q p :=
  LinearEquiv.piCongrRight (fun t ↦ cochainIso ℂ
    (SSet.Subcomplex.eqToIso (localized_intersection z U t)).symm q)

theorem cechEquiv_coboundary (q p : ℕ) (c : (presheaf z q).Cochain U p) :
    cechEquiv z U q (p+1) ((presheaf z q).coboundary U p c)=
      CechSimplicial.coboundary (localized z ∘ U) ℂ q p (cechEquiv z U q p c) := by
  funext t s
  change ((presheaf z q).coboundary U p c) t
    ((SSet.Subcomplex.eqToIso (localized_intersection z U t)).inv.app _ s)=_
  rw [LinearOpenPresheaf.coboundary_apply,CechSimplicial.coboundary_apply]
  simp only [presheaf,Finset.sum_apply,Pi.smul_apply]
  apply Finset.sum_congr rfl
  intro i _
  rfl

theorem rowsExact (q : ℕ) : (presheaf z q).RowsExact U := by
  intro p c hc
  have he : CechSimplicial.coboundary (localized z ∘ U) ℂ q (p+1) (cechEquiv z U q (p+1) c)=0 := by
    rw [← cechEquiv_coboundary,hc,map_zero]
  obtain ⟨b,hb⟩ := (show cechEquiv z U q (p+1) c ∈
    (CechSimplicial.coboundary (localized z ∘ U) ℂ q p).range from
      (CechSimplicial.row_exact (localized z ∘ U) ℂ q p).symm ▸ he)
  refine ⟨(cechEquiv z U q p).symm b,?_⟩
  apply (cechEquiv z U q (p+1)).injective
  rw [cechEquiv_coboundary,LinearEquiv.apply_symm_apply,hb]

end ANNS.SimplicialOpen
