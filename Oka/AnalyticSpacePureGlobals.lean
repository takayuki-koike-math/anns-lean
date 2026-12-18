module

public import Oka.AnalyticSpacePureCriterion

/-! Universal epimorphy is already determined by global section maps, on the coherent algebras of one-point spaces finite over the base. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.AnalyticSpace
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf StalkRing RegularSequence AnalyticChart Cartan BaseSquare TraceChange ComplexStalk StalkModule


namespace BaseChange
variable {W X Y Z : AnalyticSpace}
variable {T S : AnalyticSpace} {M : SheafOfModules.{0} Y.R} {N : SheafOfModules.{0} X.R}
variable {U V : Opens Y}
variable {f : X ⟶ Y} (a : UniversallyEpic f)

open ProperImage

def DetectsSections (f : X ⟶ Y) : Prop :=
  ∀ {M : SheafOfModules.{0} Y.R}, Coherent Y.R M →
    Function.Injective (action (Ringed.unit f.lift.σ M) ⊤)

theorem UniversallyEpic.detects (a : UniversallyEpic f) : DetectsSections f :=
  fun {_} m => Cech.inj (a.pure m) ⊤

theorem singleton_epi_of_global [Subsingleton Y]
    (t : Function.Injective (Transfer.pull f.lift.σ ⊤)) : Epi f := by
  have : Mono (UnitMap.arrow f) := by
    apply UnitMap.monic_of_sections
    intro U
    by_cases e : Nonempty U
    · obtain ⟨x⟩ := e
      have d : U = ⊤ := top_unique fun y _ => (Subsingleton.elim x.val y) ▸ x.property
      exact d.symm ▸ t
    exact fun _ _ _ => GermFamily.germ_ext fun x => (e ⟨x⟩).elim
  exact epic_of_closed (fun _ _ => (Set.toFinite _).isClosed)

theorem global_of_finite {j : W ⟶ X} {g : W ⟶ Z} {k : Z ⟶ Y} (sq : IsPullback j g f k)
    (h : IsProperMap k.base) (e : FiniteOver k.base)
    (d : Function.Injective (action (Ringed.unit f.lift.σ (directStructure k)) ⊤)) :
    Function.Injective (Transfer.pull g.lift.σ ⊤) := by
  have b := finite_structure_iso sq h e
  have l : Function.Injective (action
      (Ringed.unit f.lift.σ (directStructure k) ≫
        (direct f.lift.σ).map (structureArrow sq.flip)) ⊤) :=
    (Cech.inj (b := (direct f.lift.σ).map (structureArrow sq.flip)) inferInstance ⊤).comp d
  rw [structure_triangle] at l
  have p : Function.Injective
      (action ((direct k.lift.σ).map (Evaluated.unitMap g.lift.σ)) ⊤) :=
    fun _ _ t => l (congrArg (action
      (forward (commutes sq.flip.w) (SheafOfModules.unit W.R)) ⊤) t)
  exact p

theorem DetectsSections.universal (t : DetectsSections f) : UniversallyEpic f := by
  apply (universal_iff f).mpr
  intro D d i
  have h := proper_from_singleton i
  have e := UnitMap.finite_of_injective i h (fun _ _ _ => Subsingleton.elim _ _)
  exact singleton_epi_of_global (global_of_finite (FibreProduct.canonical f i) h e
    (t (ProperImage.coherent i h)))

theorem universal_iff_global : UniversallyEpic f ↔ DetectsSections f :=
  ⟨UniversallyEpic.detects,DetectsSections.universal⟩
end BaseChange
end Oka.Grauert.AnalyticSpace
