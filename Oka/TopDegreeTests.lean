module

public import Oka.TopDegreePull
public import Oka.AnalyticSpaceImageFibre
public import Oka.AnnihilatorSupport
public import Oka.AnalyticSpaceBaseFlatProducts
public import Oka.AnalyticSpaceOpenBase

/-! Base change for one-point tests over a Stein open of bounded dimension. -/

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

open BaseChange AnalyticDimension
open scoped ENat

theorem direct_support (k : Z ⟶ Y) (p : IsProperMap k.base) :
    moduleSupport (ProperImage.directStructure k) = Set.range k.base :=
  (StalkAnnihilator.support Y.scalars (ProperImage.coherent k p).1).symm.trans (ProperImage.locus k p)

theorem test (t : Upper f M q) (m : Coherent X.R M)
    (H : IsStein Y.A) {d : ℕ} (b : Bounded Y.A univ d)
    [Subsingleton Z] (sq : IsPullback j g f k) : IsIso (change sq q M) := by
  have p := proper_from_singleton k
  have e := UnitMap.finite_of_injective k p (fun _ _ _ => Subsingleton.elim _ _)
  apply (Projection.change_iso sq M q p e).mp
  apply compact_formula t m H b (ProperImage.coherent k p)
  rw [direct_support k p]
  exact (Set.finite_range _).isCompact

theorem neighborhood (y : Y) {P : Opens Y} (hy : y ∈ P) :
    ∃ (U : Opens Y) (d : ℕ), y ∈ U ∧ U ≤ P ∧ IsStein (OpenPart.space U).A ∧
      Bounded (OpenPart.space U).A univ d := by
  obtain ⟨d,e⟩ := localDim_finite Y.atlas (show y ∈ (univ : Set Y) from trivial)
  let n := ((d+1 : ℕ) : WithBot ℕ∞)
  have t : ⊥ < n := bot_lt_of_lt (show (0 : WithBot ℕ∞) < n from Nat.cast_pos.mpr (by omega))
  let W : Opens Y := ⟨(locus Y.A univ n)ᶜ,
    (locus_analytic Y.atlas (analytic_univ _) t).closed.isOpen_compl⟩
  have yw : y ∈ W := by
    intro h
    have l : ((d+1 : ℕ) : WithBot ℕ∞) ≤ localDim Y.A univ y := h.2
    rw [e,Nat.cast_le] at l
    omega
  obtain ⟨U,i,j,o⟩ := Y.atlas y (W ⊓ P) ⟨yw,hy⟩
  refine ⟨U,d,j,le_trans i inf_le_right,o,?_⟩
  intro z _
  have u := open_localDim Y.atlas (analytic_univ Y.A) (show U from z)
  have r : ¬ ((d+1 : ℕ) : WithBot ℕ∞) ≤ localDim Y.A univ z.val :=
    fun h => (i z.property).1 ⟨trivial,h⟩
  obtain ⟨m,l⟩ := localDim_finite Y.atlas (show z.val ∈ (univ : Set Y) from trivial)
  rw [l,Nat.cast_le] at r
  exact u.le.trans (l.le.trans (Nat.cast_le.mpr (by omega)))
end Oka.Grauert.AnalyticSpace.TopDegree
