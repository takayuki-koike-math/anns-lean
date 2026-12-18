module

public import Oka.LocalDimensionStalkFibre
public import Oka.LocalDimensionLower

/-! Dimension of a nonreduced analytic space as the Krull dimension of its full local ring. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.LocalDimension
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer AnalyticSheaf Stein Stein.Open Locality AnalyticDimension StalkRing RegularSequence IdealFamily
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {A : Functions X} {B : Functions Y} {x p : X} {y : Y}
variable {E F K : Set X} {U : Opens X}
variable {D : Set Y} {V : Opens Y} {f : TopCat.of X ⟶ TopCat.of Y}
variable {q d n k : ℕ}
variable {R : TopCat.Sheaf RingCat.{0} (TopCat.of X)}
variable {S : TopCat.Sheaf RingCat.{0} (TopCat.of Y)}
variable {M L : SheafOfModules.{0} R} {N : SheafOfModules.{0} S}
variable {T : Thickening R A} {H : Thickening S B} {g : Map A B f}
variable {P Q : IdealFamily.Ideals R} {c : ℂ →+* Coeff R ⊤}

theorem zero_local (R : TopCat.Sheaf RingCat.{0} (TopCat.of X)) :
    IdealFamily.Local (⊥ : Ideals R) := by
  intro x
  refine ⟨⊤,trivial,Empty,inferInstance,Empty.elim,?_⟩
  intro p h
  refine le_antisymm bot_le (Ideal.span_le.mpr ?_)
  rintro t ⟨i,_⟩
  exact i.elim

theorem ambient (T : Thickening R A) (a : Atlas A) (x : X) :
    let _ := StalkRing.ring T x
    localDim A univ x = ringKrullDim (stalk R x) := by
  let _ := StalkRing.ring T x
  have z : zeros (⊥ : Ideals R) = univ := by
    ext y
    let _ := StalkRing.ring T y
    let _ := StalkRing.isLocal T a y
    exact iff_of_true bot_ne_top trivial
  rw [← z]
  exact (ideal_dim T a (zero_local R) x).trans
    (ringKrullDim_eq_of_ringEquiv (RingEquiv.quotientBot (stalk R x)))

theorem stalk_lower (u : Layers.Lift T H g) (a : Atlas A) (b : Atlas B) (x : X) :
    let _ := StalkRing.ring T x
    let _ := StalkRing.ring H (f x)
    ringKrullDim (stalk R x) ≤ ringKrullDim (stalk S (f x)) +
      ringKrullDim (stalk R x ⧸ (maximal H (f x)).map (pullAt u x)) := by
  have k := lower a b g (analytic_univ _) (analytic_univ _) (mapsTo_univ f _)
    (mem_univ x)
  rw [univ_inter,ambient T a,ambient H b,fibre_dim u a b] at k
  exact k
end Oka.Grauert.LocalDimension
