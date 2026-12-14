module

public import ANNS.ChapterI.SimplicialSmallLocalComparison

/-! # Restriction from local simplices to their small counterparts -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
open CategoryTheory TopologicalSpace Function
open scoped Simplicial

namespace ANNS.SimplicialOpen
open SimplicialCochains NativeCechForms

universe u v
variable {M : Type u} [TopologicalSpace M] {X : SSet.{u}}
    (z : X ⟶ SmallSingular.singular M) {κ : Type v} (U : κ → Opens M)

def smallRestriction (W : Opens M) : (localized ((small z U).ι ≫ z) W : SSet) ⟶ (localized z W : SSet) :=
  localizedMap ((small z U).ι ≫ z) z (small z U).ι rfl W

theorem smallRestriction_bijective (W : Opens M) (i : κ) (h : W ≤ U i) (q : ℕ) :
    Bijective (cohomologyPullback ℂ (smallRestriction z U W) q) :=
  (cohomologyIso ℂ (smallLocalIso z U W i h) q).bijective

theorem small_le_ambient : small z U ≤ localized z (ambient U) := by
  intro a s hs
  obtain ⟨i,hi⟩ := (SmallSingular.mem_cover_iff M (fun i ↦ (U i : Set M)) a (z.app a s)).mp hs
  apply (mem_localized_iff z (ambient U) a s).mpr
  intro x
  exact Opens.mem_iSup.mpr ⟨i,hi x⟩

theorem smallRestriction_ambient_bijective (q : ℕ)
    (hsmall : Bijective (cohomologyPullback ℂ (SSet.Subcomplex.homOfLE (small_le_ambient z U)) q)) :
    Bijective (cohomologyPullback ℂ (smallRestriction z U (ambient U)) q) := by
  apply cohomologyPullback_bijective_of_square ℂ
    (wholeIsoOn ((small z U).ι ≫ z) (ambient U)
      (localized_ambient_eq_top ((small z U).ι ≫ z) U (small_covered z U)))
    (Iso.refl (localized z (ambient U) : SSet)) (smallRestriction z U (ambient U))
    (SSet.Subcomplex.homOfLE (small_le_ambient z U)) _ q hsmall
  ext a : 1
  apply ConcreteCategory.hom_ext
  intro s
  rfl

end ANNS.SimplicialOpen
