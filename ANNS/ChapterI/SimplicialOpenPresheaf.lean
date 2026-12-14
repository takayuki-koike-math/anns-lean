module

public import ANNS.ChapterI.LinearOpenPresheafCech
public import ANNS.ChapterI.SmallSingularSubsetIso

/-! # Actual simplicial cochains localized on open subsets

A simplicial map to the ordinary singular set gives an actual image for
each simplex. The presheaf consists of cochains on simplices whose entire
image lies in the given open set. Its differential is the literal
alternating-face coboundary, with actual restriction maps.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
open Set Function CategoryTheory TopologicalSpace
open scoped Simplicial

namespace ANNS.SimplicialOpen
open SimplicialCochains

universe u v
variable {M : Type u} [TopologicalSpace M] {X : SSet.{u}}
    (z : X ⟶ SmallSingular.singular M)

def localized (W : Opens M) : X.Subcomplex := (SmallSingular.inSubset M (W : Set M)).preimage z

theorem mem_localized_iff (W : Opens M) (a : SimplexCategoryᵒᵖ) (s : X.obj a) :
    s ∈ (localized z W).obj a ↔ ∀ x,(z.app a s).down.hom x ∈ W :=
  SmallSingular.mem_inSubset_iff M W a _

theorem localized_mono {V W : Opens M} (h : V ≤ W) : localized z V ≤ localized z W := by
  intro a s hs
  exact (mem_localized_iff z W a s).mpr (fun x ↦ h ((mem_localized_iff z V a s).mp hs x))

theorem localized_intersection {κ : Type v} (U : κ → Opens M) {p : ℕ} (t : Fin (p+1) → κ) :
    localized z (NativeCechForms.intersection U t)=CechSimplicial.intersection (localized z ∘ U) t := by
  ext a s
  rw [mem_localized_iff]
  simp only [CechSimplicial.intersection,Subfunctor.iInf_obj,Set.mem_iInter,Function.comp_apply,
    mem_localized_iff,NativeCechForms.intersection_mem]
  exact forall_comm

def inclusion {V W : Opens M} (h : V ≤ W) : (localized z V : SSet) ⟶ (localized z W : SSet) :=
  SSet.Subcomplex.homOfLE (localized_mono z h)

def presheaf (q : ℕ) : LinearOpenPresheaf.{u,u} M where
  obj W := ModuleCat.of ℂ (Cochain (localized z W : SSet) ℂ q)
  restriction _ _ h := pullback ℂ (inclusion z h) q
  restriction_refl _ x := by funext s; rfl
  restriction_comp _ _ _ _ _ x := by funext s; rfl

def differential (q : ℕ) : LinearOpenPresheaf.Hom (presheaf z q) (presheaf z (q+1)) where
  component W := SimplicialCochains.differential (localized z W : SSet) ℂ q
  natural _ _ h x := (pullback_differential ℂ (inclusion z h) q x).symm

theorem differential_square (q : ℕ) (W : Opens M) (x : (presheaf z q).obj W) :
    (differential z (q+1)).component W ((differential z q).component W x)=0 :=
  SimplicialCochains.differential_square (localized z W : SSet) ℂ q x

end ANNS.SimplicialOpen
