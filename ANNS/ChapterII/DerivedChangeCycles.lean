module

public import ANNS.ChapterII.DerivedChangeBoundary

/-! # ANNS II.3.47–49. The cycle and dimension-shift maps respect change of functor. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits

namespace ANNS.ChapterII.DerivedChange

universe u v w z

open HomologicalComplex ResolutionCycles
variable {C : Type u} [Category.{v} C] [Abelian C] [EnoughInjectives C]
    {D : Type w} [Category.{z} D] [Abelian D] {F G : C ⥤ D} [F.Additive] [G.Additive]
    (α : F ⟶ G) {A : C} {K : CochainComplex C ℕ} {a : A ⟶ K.X 0}


variable [PreservesFiniteLimits F] [PreservesFiniteLimits G]
    (h : IsAcyclicResolution F K a) (k : IsAcyclicResolution G K a)

omit [EnoughInjectives C] in
theorem cycles_natural (K : CochainComplex C ℕ) (i : ℕ) :
    α.app (K.cycles i) ≫ (cyclesComparison G K i).hom =
      (cyclesComparison F K i).hom ≫ cyclesMap (cochain α K) i := by
  rw [← cancel_mono ((applied G K).iCycles i), Category.assoc,cyclesComparison_i,
    Category.assoc,cyclesMap_i,← Category.assoc,cyclesComparison_i]
  exact (α.naturality _).symm

omit [EnoughInjectives C] in
theorem zero_natural (K : CochainComplex C ℕ) :
    α.app (K.cycles 0) ≫ (zeroCohomology G K).hom =
      (zeroCohomology F K).hom ≫ homologyMap (cochain α K) 0 := by
  simp only [zeroCohomology,Iso.trans_hom,asIso_hom]
  rw [← Category.assoc,cycles_natural,Category.assoc,Category.assoc,homologyπ_naturality]

theorem connecting_natural (i : ℕ) (e : K.ExactAt (i+1)) :
    ResolutionCycles.connecting F K i e ≫ (NatTrans.rightDerived α 1).app (K.cycles i) =
      cyclesMap (cochain α K) (i+1) ≫ ResolutionCycles.connecting G K i e := by
  unfold ResolutionCycles.connecting
  erw [← cancel_epi (cyclesComparison F K (i+1)).hom, Category.assoc, Iso.hom_inv_id_assoc,
    ← Category.assoc (cyclesComparison F K (i+1)).hom, ← cycles_natural,
    Category.assoc (α.app (K.cycles (i+1))), Iso.hom_inv_id_assoc]
  exact connecting α _ (row_shortExact K i e)

theorem firstDerived_natural (i : ℕ) :
    (NatTrans.rightDerived α 1).app (K.cycles i) ≫
      (firstDerivedIso G K i (k.exact i) (k.acyclic i)).hom =
    (firstDerivedIso F K i (h.exact i) (h.acyclic i)).hom ≫ homologyMap (cochain α K) (i+1) := by
  have := connecting_epi F K i (h.exact i) (h.acyclic i)
  rw [← cancel_epi (ResolutionCycles.connecting F K i (h.exact i)),← Category.assoc,
    connecting_natural,Category.assoc,firstDerived_characterization,← Category.assoc
      (ResolutionCycles.connecting F K i _),firstDerived_characterization,homologyπ_naturality]

omit [PreservesFiniteLimits F] [PreservesFiniteLimits G] in
theorem shiftStep_natural (i n : ℕ) :
    (NatTrans.rightDerived α (n+1+1)).app (K.cycles i) ≫ (k.shiftStep G i n).hom =
      (h.shiftStep F i n).hom ≫ (NatTrans.rightDerived α (n+1)).app (K.cycles (i+1)) := by
  rw [← cancel_epi (h.shiftStep F i n).inv,← cancel_mono (k.shiftStep G i n).inv]
  simp only [Category.assoc,Iso.hom_inv_id,Category.comp_id,Iso.inv_hom_id_assoc]
  exact derived α _ (row_shortExact K i (h.exact i)) (n+1)

omit [PreservesFiniteLimits F] [PreservesFiniteLimits G] in
theorem shiftToFirst_natural (n i j : ℕ) (hij : i+n=j) :
    (NatTrans.rightDerived α (n+1)).app (K.cycles i) ≫ (k.shiftToFirst G n i j hij).hom =
      (h.shiftToFirst F n i j hij).hom ≫ (NatTrans.rightDerived α 1).app (K.cycles j) := by
  induction n generalizing i with
  | zero => subst j; simp [IsAcyclicResolution.shiftToFirst]
  | succ n ih =>
    have eq : i + 1 + n = j := by rw [Nat.add_right_comm]; exact hij
    simp only [IsAcyclicResolution.shiftToFirst,Iso.trans_hom]
    rw [← Category.assoc,shiftStep_natural α h k i n,Category.assoc,ih _ eq,Category.assoc]

end ANNS.ChapterII.DerivedChange
