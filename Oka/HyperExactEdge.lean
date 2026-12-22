module

public import Oka.HyperDerivedEdge
public import Oka.HyperExactEvaluation

/-! For an exact functor the canonical edge is invertible on all bounded-below derived objects. -/

@[expose] public section
noncomputable section
open CategoryTheory CategoryTheory.Category CategoryTheory.Limits
open scoped Classical
namespace Oka.Grauert.Hyper.Exchange
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 132000
universe v u v' u' w w'
variable {C : Type u} [Category.{v} C] [Abelian C]
variable {D : Type u'} [Category.{v'} D] [Abelian D]
variable {X Y : C} (F : C ⥤ D) [F.Additive] [PreservesFiniteLimits F]
variable {S T : ShortComplex C}
variable [F.PreservesHomology]
open DerivedCategory

theorem exact_hom (S : ShortComplex C) : IsIso (hom F S) := by
  let h := (ShortComplex.LeftHomologyData.canonical S).map F
  have t : cycle F S = h.cyclesIso.hom := by
    rw [← cancel_mono (F.map S.iCycles),cycle_i]
    exact h.cyclesIso_hom_comp_i.symm
  have e : hom F S = h.homologyIso.hom := by
    rw [← cancel_epi (S.map F).homologyπ,hom_π,t]
    exact (h.homologyπ_comp_homologyIso_hom (S.map F)).symm
  rw [e]
  infer_instance

variable [HasDerivedCategory.{w} C] [HasDerivedCategory.{w'} D] [EnoughInjectives C]

theorem exact_model_edge (K : CochainComplex.Plus C) (n : ℤ) :
    IsIso ((edge F n).app (Plus.Q.obj K)) := by
  have := exact_unit F
  have := exact_hom F (K.obj.sc n)
  exact IsIso.of_isIso_fac_left (unit_edge F n K)

theorem exact_edge (A : Plus C) (n : ℤ) : IsIso ((edge F n).app A) := by
  obtain ⟨K,⟨e⟩⟩ := (Localization.essSurj Plus.Q (CochainComplex.Plus.quasiIso C)).mem_essImage A
  have := exact_model_edge F K n
  exact IsIso.of_isIso_fac_left (edge_natural F n e.hom)
end Oka.Grauert.Hyper.Exchange
