module

public import Oka.ConstructibleFibre
public import Oka.PrincipalPartsValues
public import Oka.PrincipalPartsFibreFree

/-! Constructibility of exact sets of Hilbert--Samuel functions on the fibres of the support. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.AnalyticSpace.Constructible
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 210000
open Transfer Stein AnalyticSheaf AnalyticSpace AnalyticSets AnalyticDimension FibreDimension PrincipalParts
variable {X Y Z W : AnalyticSpace} {E F L K S T : Set X} {D U : Set Y}
variable {f : X ⟶ Y} {n d q : ℕ}
variable {M : SheafOfModules.{0} X.R}

theorem lengths (f : X ⟶ Y) (m : Coherent X.R M) : Stratified X (relativeLength f M) :=
  of_order (relative_profile f m).order

theorem growth (f : X ⟶ Y) (m : Coherent X.R M) :
    Stratified X (fun x => (relativeLength f M x,fibreRing f x)) :=
  (lengths f m).pair (lengths f X.coherent)

theorem fibre_free (f : X ⟶ Y) (m : Coherent X.R M) :
    OnCompacts X {x | FibreFree f M x} := by
  simp_rw [fibre_free_iff f m]
  exact (growth f m).test (fun b => ∀ k, ∃ n ≥ k, MaximalGrowth b.1 b.2 n)

theorem profiles (h : ProperSupport f.base M) (m : Coherent X.R M) :
    Stratified Y (valuesOn f M) := by
  have a := support_analytic_thickening X.T X.atlas m
  exact (lengths f m).collect (analytic a) a h le_rfl

theorem profiles_generic (h : ProperSupport f.base M) (m : Coherent X.R M)
    (a : AnalyticSubset Y.A D) (r : Irreducible Y.A D) :
    ∃ (b : Set (ℕ → ℕ)) (F : Set Y), b.Finite ∧ AnalyticSubset Y.A F ∧ F ⊂ D ∧
      closure (D \ F) = D ∧ ∀ y ∈ D \ F, valuesOn f M y = b := by
  obtain ⟨b,F,t,l,e,k⟩ := (profiles h m).generic a r
  refine ⟨b,F,?_,t,l,e,k⟩
  obtain ⟨y,v⟩ := Set.not_subset.mp l.2
  rw [← k y v]
  exact ((lengths f m).finite (compact_over h (isCompact_singleton (x := y)))).subset
    (values_over f _ le_rfl (mem_singleton y))
end Oka.Grauert.AnalyticSpace.Constructible
