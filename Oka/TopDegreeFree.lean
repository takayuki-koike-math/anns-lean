module

public import Oka.TopDegreeTuples
public import Oka.ForsterStalkGenerators

/-! Finite global generators give a surjection from a tuple object, with an explicit rank bound. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.AnalyticSpace.TopDegree
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf AnalyticSpace ComplexStalk StalkRing
variable {W X Y Z : AnalyticSpace} {j : W ⟶ X} {g : W ⟶ Z} {f : X ⟶ Y} {k : Z ⟶ Y}
variable {L M P : SheafOfModules.{0} X.R} {N A B : SheafOfModules.{0} Y.R} {q : ℕ}

open Presentation SiteSections Forster

theorem tuple_generators (Y : AnalyticSpace) (I : Type) [Fintype I] :
    Thickening.Generates (tuples Y.R I) (basis Y) := by
  intro W i t x hx
  refine ⟨W,le_rfl,hx,(Submodule.mem_span_range_iff_exists_fun _).mpr
    ⟨(show Row Y.R I W from t),?_⟩⟩
  rw [rst_id]
  change (∑ j, t j • cut i (Pi.single (M := fun _ : I => Coeff Y.R ⊤) j (1 : Coeff Y.R ⊤))) =
    (show Row Y.R I W from t)
  funext u
  rw [Finset.sum_apply,Finset.sum_eq_single u]
  · simp [cut]
  · intro j _ hj
    simp [cut,Pi.single_eq_of_ne (Ne.symm hj)]
  · simp

theorem tuples_bound (Y : AnalyticSpace) (n : ℕ) : BoundedBy (tuples Y.R (Fin n)) n :=
  lower_bound _ (tuple_generators Y (Fin n))

theorem project_epi {n : ℕ} {s : Fin n → Sec N ⊤} (g : Thickening.Generates N s) :
    Epi (Presentation.project s) := by
  apply (FormalLifts.stalk_epi Y.scalars _).mpr
  intro y x
  apply (ComplexStalk.exact Y.scalars y (ShortComplex.exact_cokernel (Presentation.project s)) x).mp
  apply (quotient_ker s y x).mpr
  let _ := StalkModule.structureAt Y.scalars N y
  have e : Uniformity.familyAt Y.scalars s (show y ∈ (⊤ : Opens Y) from trivial) = ⊤ :=
    (spans_iff s).mp g y
  rw [e]
  exact Submodule.mem_top
end Oka.Grauert.AnalyticSpace.TopDegree
