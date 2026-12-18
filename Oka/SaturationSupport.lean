module

public import Oka.SaturationDense

/-! Exact support criterion for Noetherianity and for finite-point tests on all countably generated section submodules. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Saturation
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf Cartan StalkRing StalkModule JetInterpolation
variable {Y : Type} [TopologicalSpace Y] {B : Functions Y}
variable {S : TopCat.Sheaf RingCat.{0} (TopCat.of Y)}
variable (D : Thickening S B) (c : ℂ →+* Coeff S ⊤)
variable {M N : SheafOfModules.{0} S} {E F Z : Set Y} {p y : Y} {U V W : Opens Y}
variable (P Q : Submodule (Coeff S ⊤) (Sec M ⊤)) (K L : M.Submodule)
variable [T2Space Y] [LocallyCompactSpace Y] [SecondCountableTopology Y]
variable (b : Atlas B) (H : IsStein B) (hM : Coherent S M)
variable (hs : Coherent S (SheafOfModules.unit S))

include D c b H hM hs

theorem noetherian_iff :
    IsNoetherian (Coeff S ⊤) (Sec M ⊤) ↔ (moduleSupport M).Finite := by
  refine ⟨fun h => ?_,fun k => isNoetherian_def.mpr (fun P => compact D c P b H hM hs k.isCompact)⟩
  by_contra e
  obtain ⟨P,_,hp,w⟩ := proper_dense D c b H hM e
  exact hp ((show saturate P = P from fg D c P b H hM hs (h.noetherian P)).symm.trans w)

theorem support_iff :
    (∀ P : Submodule (Coeff S ⊤) (Sec M ⊤), CountablyGenerated P → Saturated P) ↔
      (moduleSupport M).Finite := by
  refine ⟨fun h => ?_,fun k P _ => fg D c P b H hM hs (compact D c P b H hM hs k.isCompact)⟩
  by_contra e
  obtain ⟨P,t,hp,w⟩ := proper_dense D c b H hM e
  exact hp ((show saturate P = P from h P t).symm.trans w)

theorem finite_tests_iff (q : CountablyGenerated P) :
    (∀ s : Sec M ⊤, (∀ E : Set Y, E.Finite → Approximable D c P s E) → s ∈ P) ↔ P.FG := by
  simp_rw [finite_iff D c P _ b hM H hs]
  rw [← countable_iff D c P b hM H hs q]
  exact ⟨fun h => le_antisymm (fun s => h s) (unit _),
    fun h _ t => (show saturate P = P from h).le t⟩
end Oka.Grauert.Saturation
