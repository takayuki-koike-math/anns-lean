module

public import Oka.HyperExactRanks
public import Oka.HyperNaturalRanks

/-! Morse inequalities for a short exact sequence via the actual connecting morphisms of the right derived functors. -/

@[expose] public section
noncomputable section
open CategoryTheory CategoryTheory.Category CategoryTheory.Limits HomologicalComplex Oka.Grauert.Hyper Oka.Grauert.AnalyticSpace.Cohomology.Double
open scoped Classical
namespace Oka.Grauert.Hyper.Numeric
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 139000
universe v u v' u' w w'
variable {C : Type u} [Category.{v} C] [Abelian C]
variable {D : Type u'} [Category.{v'} D] [Abelian D]
variable {X Y : C} (G : C ⥤ D) [G.Additive]
variable [HasInjectiveResolutions C] [PreservesFiniteLimits G]
variable (F : D ⥤ ModuleCat.{0} ℂ) [F.PreservesZeroMorphisms] [F.PreservesHomology]
variable {S : ShortComplex C}

omit [PreservesFiniteLimits G] in
theorem finite_pair {P Q R : D} {f : P ⟶ Q} {g : Q ⟶ R}
    (e : Horseshoe.ExactPair f g) (a : FiniteAt F P) (b : FiniteAt F R) :
    FiniteAt F Q :=
  finite_middle ((ShortComplex.mk f g e.zero).map F) (e.exact.map F) a b

theorem mono_zero {P Q : C} (g : P ⟶ Q) [Mono g] : Mono ((G.rightDerived 0).map g) := by
  let e := G.rightDerivedZeroIsoSelf
  have : Mono ((G.rightDerived 0).map g ≫ e.hom.app Q) := by
    rw [e.hom.naturality]
    infer_instance
  exact mono_of_mono _ (e.hom.app Q)

theorem exact_morse (e : S.ShortExact)
    (l : ∀ q, FiniteAt F ((G.rightDerived q).obj S.X₁))
    (r : ∀ q, FiniteAt F ((G.rightDerived q).obj S.X₃)) :
    NaturalMorse
      (fun q => size F ((G.rightDerived q).obj S.X₁) + size F ((G.rightDerived q).obj S.X₃))
      (fun q => size F ((G.rightDerived q).obj S.X₂)) := by
  let L := Horseshoe.longExact G e
  have t (q : ℕ) := finite_pair F (L.middle q) (l q) (r q)
  apply morse_of_step (c := fun q => rank F (L.connecting q))
  · have := e.mono_f
    have := mono_zero G S.f
    exact rank_start F (L.middle 0) (L.last 0) (t 0) (r 0)
  · exact fun i => rank_middle F (L.first i) (L.middle _) (L.last _)
      (l _) (t _) (r _)
end Oka.Grauert.Hyper.Numeric
