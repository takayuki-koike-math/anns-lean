module

public import Oka.LerayExterior

/-! Outside a compact analytic exceptional set the Remmert reduction of a 1-convex reduced space is a biholomorphism. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Leray
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf Cartan Serre
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {A : Functions X} {B : Functions Y}
variable {f : TopCat.of X ⟶ TopCat.of Y}
variable {Z E K : Set X} {L : Set Y} {I : Type}
variable {R : TopCat.Sheaf RingCat.{0} (TopCat.of X)}
variable {S : TopCat.Sheaf RingCat.{0} (TopCat.of Y)}
variable {M : SheafOfModules.{0} R}

open Oka.Grauert.Convexity

def exceptionalSet (A : Functions X) :=
  {x : X | ∃ y : X, y ≠ x ∧ Same A y x}

variable [T2Space X] [LocallyCompactSpace X] [SecondCountableTopology X]
variable (a : Atlas A)
include a

theorem exceptional_preimage (h : Convex A) :
    exceptionalSet A = (π A) ⁻¹' exceptionalValues A := by
  ext x
  constructor
  · rintro ⟨y,e,he⟩ k
    exact e (finite_single (Convexity.connected h a (Convexity.point A x)) k y x ((Convexity.same A y x).mpr he) rfl)
  · intro k
    by_contra hn
    refine k ((finite_singleton x).subset ?_)
    intro y hy
    exact Classical.byContradiction fun e => hn ⟨y,e,(Convexity.same A y x).mp hy⟩

theorem exceptional_analytic (h : Convex A) : AnalyticSubset A (exceptionalSet A) := by
  have := Convexity.locally_compact h
  have := Convexity.countable h
  rw [exceptional_preimage a h]
  have e := SupportedFibres.analytic_infinite (Convexity.projection h a) a (Convexity.atlas h a) (Convexity.proper h)
  exact analytic_preimage (Convexity.projection h a) e

theorem compact_iff : OneConvex A ↔ Convex A ∧ IsCompact (exceptionalSet A) := by
  refine ⟨fun e => ⟨e.1,?_⟩,fun e => ⟨e.1,?_⟩⟩
  · rw [exceptional_preimage a e.1]
    exact (Convexity.proper e.1).isCompact_preimage e.2.isCompact
  · have := Convexity.locally_compact e.1
    have := Convexity.countable e.1
    have h := e.2.image (π A).hom.continuous
    rw [exceptional_preimage a e.1] at h
    change IsCompact (Convexity.point A '' (Convexity.point A ⁻¹' exceptionalValues A)) at h
    rw [image_preimage_eq _ (Convexity.quotient A).surjective] at h
    exact finite_compact (Convexity.atlas e.1 a) (Convexity.stein e.1 a) h
      (SupportedFibres.analytic_infinite (Convexity.projection e.1 a) a (Convexity.atlas e.1 a) (Convexity.proper e.1))

def ordinary (e : OneConvex A) : Opens (Space A) :=
  ⟨(exceptionalValues A)ᶜ,e.2.isClosed.isOpen_compl⟩

theorem modification (e : OneConvex A) :
    ∃ d : pre (π A) (ordinary e) ≃ₜ ordinary e,
      Chart (onOpen A (pre (π A) (ordinary e))) (onOpen (Convexity.functions e.1 a) (ordinary e)) d ∧
      ∀ x, (d x).val = Convexity.point A x.val := by
  have := Convexity.locally_compact e.1
  exact exterior (Convexity.projection e.1 a) (Convexity.proper e.1) (Convexity.descent e.1 a).full
    (Convexity.connected e.1 a) (ordinary e) (fun _ hp => not_not.mp hp)
end Oka.Grauert.Leray
