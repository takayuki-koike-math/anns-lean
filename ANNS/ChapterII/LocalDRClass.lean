module

public import ANNS.ChapterII.LocalDRNaturality
public import ANNS.ChapterII.CechSignExistence

/-! # ANNS II.3.65, II.3.73. The quotient comparison on actual global cycles. -/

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

namespace Diagram
open HomologicalComplex
attribute [local instance] ANNS.ChapterII.sections_additive lemma_3_69

variable {D : Diagram E X}
    {T : SheafOfModules.{0} (Coeff X) ⥤ ModuleCat.{0} (RingOf X)} [T.Additive]
    {C : ℕ → Type} [∀ n, AddCommGroup (C n)] [∀ n, Module ℂ (C n)]
    {δ : ∀ n, C n →ₗ[ℂ] C (n+1)} (sq : ∀ n x, δ (n+1) (δ n x) = 0)


variable (K : CochainComplex (ModuleCat.{0} (RingOf X)) ℕ)
abbrev complexified (X : TopCat.{0}) (K : CochainComplex (ModuleCat.{0} (RingOf X)) ℕ) :=
  ((toComplex X).mapHomologicalComplex _).obj K

section
variable {C' D' : Type*} [Category* C'] [Abelian C'] [Category* D'] [Abelian D']
  (S : ShortComplex C') (F : C' ⥤ D') [F.Additive] [F.PreservesLeftHomologyOf S]

theorem map_π :
    F.map S.homologyπ ≫ (S.mapHomologyIso F).inv =
      (S.mapCyclesIso F).inv ≫ (S.map F).homologyπ := by
  let l := S.leftHomologyData
  rw [l.mapHomologyIso_eq F, Iso.trans_inv, CategoryTheory.Functor.mapIso_inv, Iso.symm_inv,
    ← Category.assoc, ← F.map_comp, l.homologyπ_comp_homologyIso_hom, F.map_comp, Category.assoc,
    show F.map l.π = (l.map F).π from rfl, (l.map F).π_comp_homologyIso_inv, ← Category.assoc]
  rw [l.mapCyclesIso_eq F, Iso.trans_inv, CategoryTheory.Functor.mapIso_inv, Iso.symm_inv]

end

def cycleMap (q : ℕ) :
    (toComplex X).obj (K.cycles q) ⟶ (complexified X K).cycles q :=
  ((K.sc q).mapCyclesIso (toComplex X)).inv

omit [T2Space X] [SigmaCompactSpace X] in
theorem cycleMap_i (q : ℕ) :
    cycleMap K q ≫ (complexified X K).iCycles q = (toComplex X).map (K.iCycles q) := by
  exact (Iso.inv_comp_eq _).mpr ((K.sc q).mapCyclesIso_hom_iCycles (toComplex X)).symm

omit [T2Space X] [SigmaCompactSpace X] in
theorem cycleMap_π (q : ℕ) :
    (toComplex X).map (K.homologyπ q) ≫ ((K.sc q).mapHomologyIso (toComplex X)).inv =
      cycleMap K q ≫ (complexified X K).homologyπ q :=
  map_π _ _

variable (m : D.Model T δ)

def Model.cycles (q : ℕ) (z : (D.sections T).cycles q) :
    (NonnegativeCohomology.complex δ sq).cycles q :=
  HomologicalComplex.cyclesMap (m.iso sq).hom q (cycleMap (D.sections T) q z)

theorem Model.cycles_val (q : ℕ) (z : (D.sections T).cycles q) :
    (NonnegativeCohomology.complex δ sq).iCycles q (m.cycles sq q z) =
      m.e q ((D.sections T).iCycles q z) := by
  have hc := HomologicalComplex.cyclesMap_i (m.iso sq).hom q
  have h : cycleMap (D.sections T) q ≫ HomologicalComplex.cyclesMap (m.iso sq).hom q ≫
      (NonnegativeCohomology.complex δ sq).iCycles q =
      (toComplex X).map ((D.sections T).iCycles q) ≫ (m.iso sq).hom.f q := by
    rw [hc,← Category.assoc]
    exact congrArg (· ≫ (m.iso sq).hom.f q) (cycleMap_i _ _)
  exact ConcreteCategory.congr_hom h z

theorem Model.cycles_class (q : ℕ) (z : (D.sections T).cycles q) :
    m.homology sq q ((D.sections T).homologyπ q z) =
      NonnegativeCohomology.homologyEquiv δ sq q
        ((NonnegativeCohomology.complex δ sq).homologyπ q (m.cycles sq q z)) := by
  have h := congrArg (· ≫ homologyMap (m.iso sq).hom q) (cycleMap_π (D.sections T) q)
  rw [Category.assoc, Category.assoc _ ((complexified X (D.sections T)).homologyπ q)] at h
  refine congrArg (NonnegativeCohomology.homologyEquiv δ sq q) ?_
  exact (ConcreteCategory.congr_hom h z).trans
    (ConcreteCategory.congr_hom (homologyπ_naturality (m.iso sq).hom q)
      (cycleMap (D.sections T) q z))


theorem Model.homology_class (q : ℕ) (z : (D.sections T).cycles q)
    (x : NonnegativeCohomology.cycles δ q)
    (hx : m.e q ((D.sections T).iCycles q z) = x.val) :
    m.homology sq q ((D.sections T).homologyπ q z) =
      NonnegativeCohomology.classOf δ sq q x := by
  rw [m.cycles_class, ← NonnegativeCohomology.homologyEquiv_homologyClass δ sq q x]
  apply congrArg (NonnegativeCohomology.homologyEquiv δ sq q)
  let L := NonnegativeCohomology.complex δ sq
  have h : ∀ (w : L.cycles q), L.iCycles q w = x.val → L.homologyπ q w =
      NonnegativeCohomology.homologyClass δ sq q x := by
    intro w hw
    unfold NonnegativeCohomology.homologyClass
    apply congrArg (L.homologyπ q)
    apply (ModuleCat.mono_iff_injective (L.iCycles q)).mp inferInstance
    exact hw.trans (L.i_cyclesMk _ _ _ _).symm
  exact h _ ((m.cycles_val sq q z).trans hx)

end Diagram

end ANNS.ChapterII.LocalDeRham
