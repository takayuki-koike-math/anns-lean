module

public import Oka.HyperRankBalance

/-! Rank formulas for a long exact sequence after applying an exact realization. -/

@[expose] public section
noncomputable section
open CategoryTheory CategoryTheory.Category CategoryTheory.Limits HomologicalComplex Oka.Grauert.Hyper Oka.Grauert.AnalyticSpace.Cohomology.Double
open scoped Classical
namespace Oka.Grauert.Hyper.Numeric
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 139000
universe v u
variable {D : Type u} [Category.{v} D] [Abelian D]
variable (F : D ⥤ ModuleCat.{0} ℂ) [F.PreservesZeroMorphisms] [F.PreservesHomology]
variable {A B : D}
open Oka.Grauert.AnalyticSpace.Cohomology.Row.Block
open Horseshoe
variable {P Q R : D} {f : P ⟶ A} {g : A ⟶ B} {i : B ⟶ Q} {j : Q ⟶ R}

theorem rank_pair (e : ExactPair f g) (t : FiniteAt F A) :
    rank F f + rank F g = size F A := by
  have z := (ShortComplex.exact_iff_isZero_homology _).mp e.exact
  have w := homology_size F (ShortComplex.mk f g e.zero) t
  rw [size_zero F z,zero_add] at w
  exact w

theorem rank_mono (g : A ⟶ B) [Mono g] : rank F g = size F A :=
  LinearMap.finrank_range_of_inj (f := (F.map g).hom)
    ((ModuleCat.mono_iff_injective _).mp inferInstance)

theorem rank_start [Mono g] (e : ExactPair g i) (v : ExactPair i j)
    (b : FiniteAt F B) (c : FiniteAt F Q) :
    size F A + size F Q = size F B + rank F j := by
  have l := rank_mono F g
  have m := rank_pair F e b
  have r := rank_pair F v c
  omega

theorem rank_middle (w : ExactPair f g) (e : ExactPair g i) (v : ExactPair i j)
    (a : FiniteAt F A) (b : FiniteAt F B) (c : FiniteAt F Q) :
    size F A + size F Q = size F B + rank F f + rank F j := by
  have l := rank_pair F w a
  have m := rank_pair F e b
  have r := rank_pair F v c
  omega
end Oka.Grauert.Hyper.Numeric
