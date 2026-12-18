module

public import Oka.SaturationOptimal

/-! A countably generated saturated submodule on a Stein space is finitely generated. The proof uses simultaneous discrete interpolation in the sheaf itself. -/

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
variable {M N : SheafOfModules.{0} S} {E Z : Set Y} {p y : Y} {U V W : Opens Y}
variable (P Q : Submodule (Coeff S ⊤) (Sec M ⊤)) (K L : M.Submodule)
variable (s : Sec M ⊤) (F : ℕ → Submodule (Coeff S ⊤) (Sec M ⊤)) (m : Monotone F)
variable (b : Atlas B) (hM : Coherent S M)

variable [T2Space Y] [LocallyCompactSpace Y] [SecondCountableTopology Y]
variable (H : IsStein B)
include D c b H hM

include m in
theorem bounded (k : Saturated P) (e : P ≤ ⨆ n, F n) :
    ∃ n, P ≤ saturate (F n) := by
  obtain ⟨s,hs,h⟩ := optimal D c P F m b hM (e.trans (unit _)) H
  rw [show saturate P = P from k] at hs h
  obtain ⟨n,t⟩ := (Submodule.mem_iSup_of_directed _ m.directed_le).mp (e hs)
  exact ⟨n,(h n).mp (unit _ t)⟩

include m in
theorem stationary (k : ∀ n, Saturated (F n)) :
    Saturated (⨆ n, F n) ↔ ∃ n, F n = ⨆ i, F i := by
  refine ⟨fun e => ?_,?_⟩
  · obtain ⟨n,t⟩ := bounded D c _ F m b hM H e le_rfl
    rw [show saturate (F n) = _ from k n] at t
    exact ⟨n,le_antisymm (le_iSup _ _) t⟩
  rintro ⟨n,e⟩
  rw [← e]
  exact k n

variable (hs : Coherent S (SheafOfModules.unit S))
include hs

theorem countable_iff (q : CountablyGenerated P) : Saturated P ↔ P.FG := by
  refine ⟨fun k => ?_,fg D c P b H hM hs⟩
  obtain ⟨L,m,f,e⟩ := exhaust P q
  rw [e] at k ⊢
  obtain ⟨n,u⟩ := (stationary D c L m b hM H
    (fun n => fg D c _ b H hM hs (f n))).mp k
  rw [← u]
  exact f n

theorem submodule_iff (k : Saturated P) : CountablyGenerated P ↔ P.FG := by
  refine ⟨fun q => (countable_iff D c P b hM H hs q).mp k,fun h => ?_⟩
  obtain ⟨G,g,e⟩ := Submodule.fg_def.mp h
  exact ⟨G,g.countable,e⟩
end Oka.Grauert.Saturation
