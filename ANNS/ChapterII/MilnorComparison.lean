module

public import ANNS.ChapterII.MilnorCanonical
public import ANNS.ChapterII.MilnorInteger

/-! # ANNS II.3.119. The comparison under Mittag-Leffler on the preceding cohomology -/

@[expose] public section
noncomputable section

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite

namespace ANNS.ChapterII

universe u

open scoped Simplicial
open _root_.AlgebraicTopology
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace OrderedCech

variable {X : TopCat.{u}} {ι κ τ : Type u}

namespace Comparison

open HomologicalComplex CategoryTheory.Abelian
attribute [local instance] has_ext
set_option maxHeartbeats 900000
set_option synthInstance.maxHeartbeats 150000

namespace Towers

attribute [local instance] enough_towers
variable (K : CochainComplex objects.{u} ℕ) (q : ℕ)

theorem comparison_of_ml (h : ∀ i, ML (K.X i)) (hc : ML (K.homology q)) :
    ∃ e : (together K).homology (q+1) ≅ inverseLimit.obj (K.homology (q+1)),
      ∀ i, e.hom ≫ limit.π (K.homology (q+1)) i =
        homologyMap (stageProjection K i) (q+1) ≫
          ((K.sc (q+1)).mapHomologyIso (atStage i)).hom := by
  obtain ⟨i,p,w,hs,_,hp⟩ := equation_88 K q h
  have : Epi p := hs.epi_g
  have : Mono p := hs.exact.mono_g ((first_derived_vanishes _ hc).eq_of_src _ _)
  have := isIso_of_mono_of_epi p
  exact ⟨asIso p,fun n ↦ milnor_projection K (q+1) n p hp⟩

theorem comparison_of_ml_int (K : ZComplex.{u}) (q : ℤ)
    (h : ∀ i, ML (K.X i)) (hc : ML (K.homology q)) :
    Nonempty ((termLimit K).homology (q+1) ≅ inverseLimit.obj (K.homology (q+1))) := by
  obtain ⟨i,p,w,hs⟩ := equation_88_int K q h
  have : Epi p := hs.epi_g
  have : Mono p := hs.exact.mono_g ((first_derived_vanishes _ hc).eq_of_src _ _)
  have := isIso_of_mono_of_epi p
  exact ⟨asIso p⟩

end Towers

end Comparison

end OrderedCech

end ANNS.ChapterII
