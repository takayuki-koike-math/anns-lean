module

public import Oka.AnalyticSpaceImageFibre
public import Oka.AnnihilatorCoherence

/-! The analytic image of a proper morphism as the smallest closed analytic subspace through which it factors. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.AnalyticSpace
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf StalkRing RegularSequence AnalyticChart StalkModule


namespace ProperImage
variable {W X Y Z : AnalyticSpace}
variable (f : X ⟶ Y) {y : Y} {U V : Opens Y}

variable (h : IsProperMap f.base)

abbrev space := (ideal f h).space

abbrev inclusion : space f h ⟶ Y := (ideal f h).inclusion

def core : X ⟶ space f h :=
  (ideal f h).descend f (to_kernel f)

theorem factorization : core f h ≫ inclusion f h = f :=
  (ideal f h).descend_comp f (to_kernel f)

theorem onto : Function.Surjective (core f h).base := by
  intro z
  obtain ⟨x,hx⟩ := (locus f h).le (show (inclusion f h).base z ∈ (ideal f h).locus from
    (show (z : (ideal f h).locus).val ∈ (ideal f h).locus from z.property))
  exact ⟨x,(ideal f h).immersion.closed.injective hx⟩

include h in
theorem ideal_coherent :
    Coherent Y.R (StalkAnnihilator.ideal Y.scalars (directStructure f)).toSheafOfModules :=
  StalkAnnihilator.coherent Y.T Y.scalars Y.coherent (coherent f h)

theorem killed_iff (F : ClosedIdeal Y) :
    F.Killed f ↔ F.ideal ≤ (ideal f h).ideal := by
  constructor
  · intro k y r hr
    refine (over f h r).mpr fun x e => ?_
    subst y
    exact k x hr
  intro t x
  exact (t (f.base x)).trans (to_kernel f x)

theorem universal (F : ClosedIdeal Y) :
    (∃! g : X ⟶ F.space, g ≫ F.inclusion = f) ↔ F.ideal ≤ (ideal f h).ideal :=
  (F.factor_iff f).trans (killed_iff f h F)

theorem smallest (F : ClosedIdeal Y) :
    (∃! k : space f h ⟶ F.space, k ≫ F.inclusion = inclusion f h) ↔ F.Killed f := by
  rw [F.factor_iff]
  constructor
  · intro t
    have a := t.comp F (core f h)
    rwa [factorization] at a
  intro t x
  exact ((killed_iff f h F).mp t _).trans ((ideal f h).killed x)
end ProperImage
end Oka.Grauert.AnalyticSpace
