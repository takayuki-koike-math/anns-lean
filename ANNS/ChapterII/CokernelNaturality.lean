module

public import ANNS.ChapterII.CyclesNaturality

/-! # ANNS II.3.47–49. The canonical cokernel comparison -/

@[expose] public section
noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace ANNS.ChapterII

universe u v w z

variable {C : Type u} [Category.{v} C] [Abelian C] [EnoughInjectives C]
    {D : Type w} [Category.{z} D] [Abelian D] (F : C ⥤ D) [F.Additive]

open HomologicalComplex

namespace ResolutionCycles

variable [PreservesFiniteLimits F]

variable {K L : CochainComplex C ℕ} {A B : C} {a : A ⟶ K.X 0} {b : B ⟶ L.X 0}
    (h : IsAcyclicResolution F K a) (k : IsAcyclicResolution F L b)
    (φ : K ⟶ L)

abbrev appliedMap : applied F K ⟶ applied F L :=
  (F.mapHomologicalComplex _).map φ

omit [EnoughInjectives C] in
theorem cycles_natural (i : ℕ) :
    F.map (cyclesMap φ i) ≫ (cyclesComparison F L i).hom =
      (cyclesComparison F K i).hom ≫ cyclesMap (appliedMap F φ) i := by
  rw [← cancel_mono ((applied F L).iCycles i), Category.assoc, cyclesComparison_i,
    Category.assoc, cyclesMap_i, ← Category.assoc, cyclesComparison_i, ← F.map_comp, cyclesMap_i,
    F.map_comp]
  rfl

omit [EnoughInjectives C] in
theorem zero_natural :
    F.map (cyclesMap φ 0) ≫ (zeroCohomology F L).hom =
      (zeroCohomology F K).hom ≫ homologyMap (appliedMap F φ) 0 := by
  simp only [zeroCohomology, Iso.trans_hom, asIso_hom]
  rw [← Category.assoc, cycles_natural, Category.assoc, Category.assoc, homologyπ_naturality]

theorem firstDerived_characterization (i : ℕ) (he : K.ExactAt (i+1))
    (ha : definition_3_48 F (K.X i)) :
    connecting F K i he ≫ (firstDerivedIso F K i he ha).hom =
      (applied F K).homologyπ (i+1) := by
  have h := connecting_exact F K i he
  have hi := connecting_epi F K i he ha
  let T := ShortComplex.mk _ _ h.choose
  have : Epi T.g := hi
  have ht : T.Exact := h.choose_spec
  exact IsColimit.comp_coconePointUniqueUpToIso_hom ht.gIsCokernel
    ((applied F K).homologyIsCokernel i (i+1) (by simp)) WalkingParallelPair.one

theorem connecting_natural (i : ℕ) :
    connecting F K i (h.exact i) ≫ (F.rightDerived 1).map (cyclesMap φ i) =
      cyclesMap (appliedMap F φ) (i+1) ≫ connecting F L i (k.exact i) := by
  have H : connectingZero F (row_shortExact K i (h.exact i)) ≫
      (F.rightDerived 1).map (cyclesMap φ i) =
      F.map (cyclesMap φ (i+1)) ≫ connectingZero F (row_shortExact L i (k.exact i)) :=
    proposition_3_47_iii_zero_naturality F _ _ (rowMap φ i)
  unfold connecting
  erw [← cancel_epi (cyclesComparison F K (i+1)).hom, Category.assoc, Iso.hom_inv_id_assoc,
    ← Category.assoc (cyclesComparison F K (i+1)).hom, ← cycles_natural,
    Category.assoc (F.map (cyclesMap φ (i+1))), Iso.hom_inv_id_assoc]
  exact H

theorem firstDerived_natural (i : ℕ) :
    (F.rightDerived 1).map (cyclesMap φ i) ≫ (firstDerivedIso F L i (k.exact i) (k.acyclic i)).hom =
      (firstDerivedIso F K i (h.exact i) (h.acyclic i)).hom ≫ homologyMap (appliedMap F φ) (i+1) := by
  have := connecting_epi F K i (h.exact i) (h.acyclic i)
  rw [← cancel_epi (connecting F K i (h.exact i)), ← Category.assoc, connecting_natural F h k φ,
    Category.assoc, firstDerived_characterization, ← Category.assoc (connecting F K i _),
    firstDerived_characterization,homologyπ_naturality]

end ResolutionCycles

end ANNS.ChapterII
