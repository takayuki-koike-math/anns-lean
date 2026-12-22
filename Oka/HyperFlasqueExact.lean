module

public import Oka.HyperDirectLeft
public import Oka.DerivedSectionsCycles
public import Oka.FiniteCohomology

/-! Exactness on sections above a flasque kernel, and computation of derived direct images and sections. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite CategoryTheory.Limits Oka.Transfer Oka.AnalyticSheaf Oka.Stein Oka.Grauert Oka.Grauert.Hyper Oka Oka.Grauert.Ringed Oka.Grauert.DerivedSections Oka.Grauert.Serre
open scoped Classical
namespace Oka.Grauert.Hyper
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 128000
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {R : TopCat.Sheaf RingCat.{0} (TopCat.of X)}
variable {S : TopCat.Sheaf RingCat.{0} (TopCat.of Y)}
variable {f : TopCat.of X ⟶ TopCat.of Y} (σ : Arrow R S f)
variable (T : ShortComplex (SheafOfModules.{0} R))
variable (U : Opens X)
attribute [local instance] DerivedSections.additive

theorem flasque_lift (e : T.ShortExact) (a : Flasque T.X₁) :
    Function.Surjective (action T.g U) := by
  let _ : TopCat.Sheaf.IsFlasque ((T.map (SheafOfModules.toSheaf R)).X₁) := a
  exact (AddCommGrpCat.epi_iff_surjective _).mp
    (TopCat.Sheaf.IsFlasque.epi_of_shortExact (U := U) (under_exact e))

theorem direct_short (e : T.ShortExact) (a : Flasque T.X₁) :
    (T.map (direct σ)).ShortExact := by
  obtain ⟨b,c⟩ := (Functor.preservesFiniteLimits_iff_forall_exact_map_and_mono _).mp
    (direct_left σ) T e
  refine ShortComplex.ShortExact.mk' b c (epi_of_lifts _ ?_)
  intro V s x hx
  obtain ⟨t,ht⟩ := flasque_lift T (pre f V) e a (upstairs σ T.X₃ V s)
  refine ⟨V,le_rfl,hx,(upstairs σ T.X₂ V).symm t,?_⟩
  rw [rst_id]
  exact ht

theorem ev_short (e : T.ShortExact) (a : Flasque T.X₁) :
    (T.map (ev R U)).ShortExact := by
  obtain ⟨b,c⟩ := (Functor.preservesFiniteLimits_iff_forall_exact_map_and_mono (ev R U)).mp
    inferInstance T e
  exact ShortComplex.ShortExact.mk' b c
    ((ModuleCat.epi_iff_surjective _).mpr (flasque_lift T U e a))

theorem direct_computes : Computes (direct σ) Flasque :=
  flasque_adapted.computes _ (direct_short σ)

theorem ev_computes : Computes (ev R U) Flasque :=
  flasque_adapted.computes _ (fun T => ev_short T U)

theorem direct_flasque {A : SheafOfModules.{0} R} (h : Flasque A) :
    Flasque ((direct σ).obj A) :=
  Cartan.push_flasque f h
end Oka.Grauert.Hyper
