module

public import Oka.PrincipalPartsComparison
public import Oka.FlatLengthCriterion
public import Oka.ForsterUnit

/-! The Hilbert--Samuel function of the local ring as the full profile of the structure sheaf. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.AnalyticSpace.PrincipalParts
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 95000
open Transfer Stein AnalyticSheaf AnalyticSpace StalkRing ComplexStalk RegularSequence BaseChange FibreDimension
variable {W X Y Z U V : AnalyticSpace}
variable {f : X ⟶ Y} {p q : W ⟶ X} {s : X ⟶ W}
variable {j : U ⟶ W} {g : U ⟶ pt} {a : U ⟶ X} {x : X} {y : Y} {z : U}
variable {M L : SheafOfModules.{0} X.R} {N : SheafOfModules.{0} W.R}
variable {n d k : ℕ}

open LocalRank Forster.First

theorem one_at (x : X) : size X.T X.scalars (unit X) x = 1 := by
  refine le_antisymm (unit_bound X x) (Nat.pos_of_ne_zero ?_)
  intro he
  have h := (size_zero X.T X.scalars (unit X) x X.atlas
    (RingHom.ext X.reduce_constant) X.coherent.1).mp he
  have e := _root_.Oka.Grauert.Nullstellensatz.unitEquiv X.scalars x
  have t := Principal.off_stalk X.scalars x h
  exact zero_ne_one (e.injective (t.elim (e 0) (e 1)))

theorem unit_basis (x : X) : FreeNear (unit X) x 1 := by
  have h : FreeAt X.scalars (unit X) x := by
    let _ := StalkModule.structureAt X.scalars (unit X) x
    exact Module.Free.of_equiv (_root_.Oka.Grauert.Nullstellensatz.unitEquiv X.scalars x)
  obtain ⟨r,l⟩ := (free_iff X.T X.scalars (unit X) x X.coherent).mp h
  have e := size_of_near X.T X.scalars (unit X) x X.atlas (RingHom.ext X.reduce_constant) l
  rw [one_at] at e
  exact e.symm ▸ l

def ring (x : X) (n : ℕ) := ringLength X.T X.scalars x (n+1)

theorem structure_eq (x : X) : absoluteLength (unit X) x = ring x := by
  funext n
  rw [absoluteLength,ring,length_eq X.T X.scalars (unit X) x X.atlas
    (RingHom.ext X.reduce_constant) (unit_basis x),one_mul]

theorem ring_profile (X : AnalyticSpace) : Profile (X := X) (ring (X := X)) := by
  rw [← show absoluteLength (unit X) = ring (X := X) from funext structure_eq]
  exact absolute_profile X.coherent
end Oka.Grauert.AnalyticSpace.PrincipalParts
