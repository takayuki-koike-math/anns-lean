module

public import ANNS.ChapterII.LocalDRRealMap
public import ANNS.ChapterII.LocalDRCompare

/-! # ANNS II.3.65, II.3.73. The same normalizations in the module and abelian categories. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 340000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite

namespace ANNS.ChapterII.LocalDeRham.Realized

open FunctionRegularity SheafModules
open scoped ContDiff Manifold
variable {X : TopCat.{0}} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [ChartedSpace E X] {U V W : Opens X} {P Q : LinearOpenPresheaf.{0,0} X}
variable [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ,E) ∞ X] [T2Space X] [SigmaCompactSpace X]


open OrderedCech (AbSheaf)
open HomologicalComplex ResolutionCycles NonnegativeCohomology Diagram
attribute [local instance] ANNS.ChapterII.sections_additive lemma_3_69 OrderedCech.Comparison.enough

variable {D : Diagram E X} {A : SheafOfModules.{0} (Coeff X)}
    {a : A ⟶ D.K.X 0}
    {T : SheafOfModules.{0} (Coeff X) ⥤ ModuleCat.{0} (RingOf X)}
    [T.Additive] [PreservesFiniteLimits T]
    {G : AbSheaf X ⥤ AddCommGrpCat.{0}} [G.Additive] [PreservesFiniteLimits G]
    (e : T ⋙ toComplex X ⋙ forgetℂ ≅ toTopSheaf (Coeff X) ⋙ G)
    (ha : ∀ I : SheafOfModules.{0} (Coeff X), Injective I →
        definition_3_48 G ((toTopSheaf (Coeff X)).obj I))
    (h : IsAcyclicResolution T D.K a)
    {C : ℕ → Type} [∀ n, AddCommGroup (C n)] [∀ n, Module ℂ (C n)]
    {δ : ∀ n, C n →ₗ[ℂ] C (n+1)} (sq : ∀ n x, δ (n+1) (δ n x) = 0)
    (m : D.Model T δ)


open DerivedSquare (side reindex projected)

include e ha h in
theorem resolution :
    IsAcyclicResolution G (applied (toTopSheaf (Coeff X)) D.K)
      ((toTopSheaf (Coeff X)).map a) :=
  DerivedSquare.map_resolution (toTopSheaf (Coeff X)) h
    (fun i ↦ (DerivedSquare.side_acyclic_iff (toTopSheaf (Coeff X)) (toComplex X ⋙ forgetℂ)
      e ha _).mpr (h.acyclic i))

def model : applied forgetℂ (complex δ sq) ≅
    applied G (applied (toTopSheaf (Coeff X)) D.K) :=
  DerivedAcross.change forgetℂ
    (reindex (toTopSheaf (Coeff X)) (toComplex X) forgetℂ e D.K) (m.iso sq)

omit [PreservesFiniteLimits T] [PreservesFiniteLimits G] in
theorem model_apply (n : ℕ) (s : C n) :
    (model e sq m).hom.f n s = e.hom.app (D.K.X n) ((m.e n).symm s) := rfl

theorem compatible (q : ℕ) (x : (T.rightDerived q).obj A) :
    comparison (resolution e ha h) sq (model e sq m) q
      ((side (toTopSheaf (Coeff X)) (toComplex X ⋙ forgetℂ) e ha q).hom.app A x) =
      m.compare sq h q x := by
  let R := toTopSheaf (Coeff X)
  let k := resolution e ha h
  have he := DerivedSquare.project_realize R (toComplex X) forgetℂ e ha h k q
  have hh := DerivedAcross.realize_change k forgetℂ
    (reindex R (toComplex X) forgetℂ e D.K) (m.iso sq) q
  have hr : (side R (toComplex X ⋙ forgetℂ) e ha q).hom.app A ≫
      (DerivedAcross.realize k forgetℂ (model e sq m) q).hom =
        forgetℂ.map (projected (toComplex X) h q).hom ≫
          forgetℂ.map (homologyMap (m.iso sq).hom q) := by
    exact (congrArg ((side R (toComplex X ⋙ forgetℂ) e ha q).hom.app A ≫ ·) hh).trans
      ((Category.assoc _ _ _).symm.trans
        (congrArg (· ≫ forgetℂ.map (homologyMap (m.iso sq).hom q)) he))
  have e₀ := ConcreteCategory.congr_hom hr x
  simp only [ConcreteCategory.comp_apply] at e₀
  have e₁ := congrArg (homologyEquiv δ sq q) e₀
  rw [comparison_apply]
  exact e₁

end ANNS.ChapterII.LocalDeRham.Realized
