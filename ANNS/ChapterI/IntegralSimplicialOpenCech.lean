module

public import ANNS.ChapterI.IntegralSimplicialOpenPresheaf
public import ANNS.ChapterI.IntegralCechSimplicialAugmentation
public import ANNS.ChapterI.IntegralSimplicialCochainIso
public import ANNS.ChapterI.IntegralLinearOpenPresheafEquiv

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

namespace ANNS.Integral.SimplicialOpen
open ANNS.Integral.SimplicialCochains

universe u v w
variable (F : Type w) [AddCommGroup F]
variable {M : Type u} [TopologicalSpace M] {X : SSet.{u}}
    (z : X ⟶ SmallSingular.singular M) {κ : Type v} (U : κ → Opens M)

def cechEquiv (q p : ℕ) : (presheaf F z q).Cochain U p ≃ₗ[ℤ]
    CechSimplicial.Cochain (localized z ∘ U) F q p :=
  LinearEquiv.piCongrRight (fun t ↦ cochainIso F
    (SSet.Subcomplex.eqToIso (localized_intersection z U t)).symm q)

theorem cechEquiv_coboundary (q p : ℕ) (c : (presheaf F z q).Cochain U p) :
    cechEquiv F z U q (p+1) ((presheaf F z q).coboundary U p c)=
      CechSimplicial.coboundary (localized z ∘ U) F q p (cechEquiv F z U q p c) := by
  funext t s
  change ((presheaf F z q).coboundary U p c) t
    ((SSet.Subcomplex.eqToIso (localized_intersection z U t)).inv.app _ s)=_
  rw [LinearOpenPresheaf.coboundary_apply,CechSimplicial.coboundary_apply]
  simp only [presheaf,Finset.sum_apply,Pi.smul_apply]
  apply Finset.sum_congr rfl
  intro i _
  rfl

theorem rowsExact (q : ℕ) : (presheaf F z q).RowsExact U := by
  intro p c hc
  have he : CechSimplicial.coboundary (localized z ∘ U) F q (p+1) (cechEquiv F z U q (p+1) c)=0 := by
    rw [← cechEquiv_coboundary F,hc,map_zero]
  obtain ⟨b,hb⟩ := (show cechEquiv F z U q (p+1) c ∈
    (CechSimplicial.coboundary (localized z ∘ U) F q p).range from
      (CechSimplicial.row_exact (localized z ∘ U) F q p).symm ▸ he)
  refine ⟨(cechEquiv F z U q p).symm b,?_⟩
  apply (cechEquiv F z U q (p+1)).injective
  rw [cechEquiv_coboundary F,LinearEquiv.apply_symm_apply,hb]

end ANNS.Integral.SimplicialOpen
