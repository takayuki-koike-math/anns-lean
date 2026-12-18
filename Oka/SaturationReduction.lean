module

public import Oka.SaturationCountable

/-! Every submodule has a countably generated submodule with the same saturation. Compact support forces every submodule to be finitely generated. -/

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

include D b hM

theorem reduction :
    ∃ Q ≤ P, CountablyGenerated Q ∧ ∀ p, localSpan c Q p = localSpan c P p := by
  let K := CompactExhaustion.choice Y
  choose L l e h using fun n => finite_reduction D c P b hM (K.isCompact n)
  choose G g r using fun n => Submodule.fg_def.mp (e n)
  refine ⟨⨆ n, L n,iSup_le l,⟨⋃ n, G n,countable_iUnion fun n => (g n).countable,?_⟩,?_⟩
  · simp only [Submodule.span_iUnion,r]
  intro p
  obtain ⟨n,hp⟩ := K.exists_mem p
  exact le_antisymm (local_mono c (iSup_le l) p)
    ((h n p hp).ge.trans (local_mono c (le_iSup L n) p))

include c in
theorem dense_countable :
    ∃ Q ≤ P, CountablyGenerated Q ∧ saturate Q = saturate P := by
  obtain ⟨Q,i,e,h⟩ := reduction D c P b hM
  exact ⟨Q,i,e,le_antisymm (monotone i) ((compare D c P Q b hM).mpr fun p => (h p).ge)⟩

include H hs c in
theorem compact (k : IsCompact (moduleSupport M)) : P.FG := by
  obtain ⟨L,i,l,e⟩ := finite_reduction D c P b hM k
  have t : saturate P ≤ saturate L := by
    apply (compare D c P L b hM).mpr
    intro p
    by_cases hp : p ∈ moduleSupport M
    · exact (e p hp).ge
    have h := (Adic.stalk_zero_iff c p hM.1).mpr hp
    exact fun v _ => (h.elim v 0).symm ▸ (localSpan c L p).zero_mem
  have r : saturate L = L := fg D c L b H hM hs l
  rw [show P = L from le_antisymm ((unit P).trans (t.trans r.le)) i]
  exact l
end Oka.Grauert.Saturation
