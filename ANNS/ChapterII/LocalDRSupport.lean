module

public import ANNS.ChapterII.LocalDRGlobal

/-! # ANNS II.3.65, II.3.73. Vanishing on open sets and the support of a global section. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite

namespace ANNS.ChapterII.LocalDeRham

open FunctionRegularity SheafModules
open scoped ContDiff Manifold
variable {X : TopCat.{0}} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [ChartedSpace E X] {U V W : Opens X} {P Q : LinearOpenPresheaf.{0,0} X}
variable [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ,E) ∞ X] [T2Space X] [SigmaCompactSpace X]

namespace Weights

variable (w : Weights E P)

def support (s : P.obj ⊤) : Set X := supp (Coeff X) (F := w.term) s

theorem support_closed (s : P.obj ⊤) : IsClosed (w.support s) :=
  supp_closed (Coeff X) (F := w.term) s

theorem vanishes (U : Opens X) (s : P.obj ⊤) :
    P.restriction U ⊤ le_top s = 0 ↔ ∀ x ∈ U, x ∉ w.support s := by
  have e (x : X) (hx : x ∈ U) :
      SheafModules.family (Coeff X) w.term (U := U) (P.restriction U ⊤ le_top s) x =
      SheafModules.family (Coeff X) w.term (U := ⊤) s x := by
    rw [family_eq _ _ _ x hx,family_eq _ _ _ x trivial]
    exact germ_res _ w.term (homOfLE (le_top : U ≤ ⊤)) s x hx
  have z (x : X) (hx : x ∈ U) : SheafModules.family (Coeff X) w.term (U := U) 0 x = 0 := by
    rw [family_eq _ _ _ x hx]
    exact map_zero (TopCat.Presheaf.germ w.term.val.presheaf U x hx).hom
  constructor
  · intro hs x hx h
    apply h
    rw [← e x hx,hs,z x hx]
  · intro h
    apply sec_ext _ w.term (U := U)
    intro x hx
    exact (e x hx).trans ((not_not.mp (h x hx)).trans (z x hx).symm)

theorem supported_iff (s : P.obj ⊤) (K : Set X) (hK : IsClosed K) :
    w.support s ⊆ K ↔ P.restriction ⟨Kᶜ,hK.isOpen_compl⟩ ⊤ le_top s = 0 := by
  rw [w.vanishes]
  exact ⟨fun h _ hx hy ↦ hx (h hy),fun h x hx ↦ Classical.byContradiction fun hy ↦ h x hy hx⟩

theorem compact_iff (s : P.obj ⊤) :
    s ∈ w.compact ↔ ∃ K : Compacts X,
      P.restriction ⟨(K : Set X)ᶜ,K.isCompact.isClosed.isOpen_compl⟩ ⊤ le_top s = 0 := by
  constructor
  · intro h
    exact ⟨⟨w.support s,h⟩,(w.supported_iff s _ (w.support_closed s)).mp Set.Subset.rfl⟩
  · rintro ⟨K,hK⟩
    exact K.isCompact.of_isClosed_subset (w.support_closed s)
      ((w.supported_iff s K K.isCompact.isClosed).mpr hK)

variable (v : Weights E Q) (f : LinearOpenPresheaf.Hom P Q)

def compMap : w.compact →ₗ[ℂ] v.compact where
  toFun s := ⟨f.component ⊤ s.val,IsCompact.of_isClosed_subset
    (show IsCompact (w.support s.val) from s.property) (v.support_closed _)
    (supp_image (Coeff X) (w.map v f) s.val)⟩
  map_add' x y := Subtype.ext (map_add (f.component ⊤) x.val y.val)
  map_smul' a x := Subtype.ext (map_smul (f.component ⊤) a x.val)

end Weights

end ANNS.ChapterII.LocalDeRham
