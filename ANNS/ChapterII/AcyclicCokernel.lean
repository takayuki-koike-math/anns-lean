module

public import ANNS.ChapterII.ResolutionCycles
public import ANNS.ChapterII.LeftExactCycles

/-! # ANNS II.3.47–49. Positive cohomology as a first derived functor on cycles -/

@[expose] public section
noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace ANNS.ChapterII

universe u v w z

variable {C : Type u} [Category.{v} C] [Abelian C] [EnoughInjectives C]
    {D : Type w} [Category.{z} D] [Abelian D] (F : C ⥤ D) [F.Additive]

namespace ResolutionCycles

variable [PreservesFiniteLimits F] (K : CochainComplex C ℕ) (i : ℕ)
    (he : K.ExactAt (i+1)) (ha : definition_3_48 F (K.X i))

def connecting : (applied F K).cycles (i+1) ⟶ (F.rightDerived 1).obj (K.cycles i) :=
  (cyclesComparison F K (i+1)).inv ≫ connectingZero F (row_shortExact K i he)

theorem connecting_exact :
    ExactPair ((applied F K).toCycles i (i+1)) (connecting F K i he) := by
  have e : ExactPair (F.map (K.toCycles i (i+1))) (connectingZero F (row_shortExact K i he)) :=
    (proposition_3_47_iii_zero F (row_shortExact K i he)).2.2.1
  refine e.transport (Iso.refl _) (cyclesComparison F K (i+1)).symm (Iso.refl _) ?_ ?_
  · simp only [Iso.symm_hom, Iso.refl_hom, Category.id_comp]
    rw [← toCycles_comparison F K i, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  · exact Category.comp_id _

include ha in
theorem connecting_epi : Epi (connecting F K i he) := by
  have e := connectingZero_epi F (row_shortExact K i he) ha
  exact @epi_comp _ _ _ _ _ (cyclesComparison F K (i+1)).inv
    inferInstance (connectingZero F (row_shortExact K i he)) e

/-- Compare two cokernels of the same map into cycles. -/
def firstDerivedIso (he : K.ExactAt (i+1)) (ha : definition_3_48 F (K.X i)) :
    (F.rightDerived 1).obj (K.cycles i) ≅ (applied F K).homology (i+1) := by
  have h := connecting_exact F K i he
  have hi := connecting_epi F K i he ha
  let T := ShortComplex.mk _ _ h.choose
  have : Epi T.g := hi
  have ht : T.Exact := h.choose_spec
  exact IsColimit.coconePointUniqueUpToIso ht.gIsCokernel
    ((applied F K).homologyIsCokernel i (i+1) (by simp))

end ResolutionCycles

end ANNS.ChapterII
