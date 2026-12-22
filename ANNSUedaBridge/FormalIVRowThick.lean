module

public import Oka.SteinMatrices
public import Oka.GenerationSections
public import ANNSUedaBridge.FormalAdicPowers

/-! # ANNS IV.2.14. A single family of global sections works over smaller Stein opens of a thickening -/

@[expose] public section
noncomputable section
open Function Set
open scoped Classical
namespace ANNS.ChapterIV.SteinLimit
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 240000
set_option maxRecDepth 5200

open CategoryTheory Opposite AlgebraicGeometry TopologicalSpace Filter Topology
open ANNS.ChapterII Ringed ANNS.ChapterIII ComplexGeometry AnalyticGeometry
open Coherence QuotientCoherence
open ANNS.ChapterIV.JetTopology
open FormalPrinciple.Change

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option Elab.async false

namespace Relations
open CategoryTheory.Limits Oka.AnalyticSheaf Oka.Transfer Oka.SiteSections Oka.Stein Oka.Grauert
variable {X : Type} [TopologicalSpace X]
variable {S : TopCat.Sheaf RingCat.{0} (TopCat.of X)} {M : SheafOfModules.{0} S}
variable {A : Oka.Stein.Functions X} {I J : Type} [Fintype I]
variable {U V W : Opens X} {K : Set X}
variable [T2Space X] [LocallyCompactSpace X] [SecondCountableTopology X]

/-- The sheaf on X can be the restriction to an open subspace with nilpotents. -/
theorem solve_subopen (D : Thickening S A)
    (hc : Oka.AnalyticSheaf.Coherent S (SheafOfModules.unit S))
    (hm : Oka.AnalyticSheaf.Coherent S M)
    {s : I → Oka.Transfer.Sec M ⊤}
    (g : Thickening.Generates M (fun i => rst M (le_top (a := U)) (s i)))
    (j : W ≤ U) (hw : SteinOpen A W) (x : Oka.Transfer.Sec M W) :
    ∃ a, lin s le_top a = x := by
  let _ : LocallyCompactSpace W := W.isOpen.locallyCompactSpace
  let t (i : I) := (Open.sec W M ⊤).symm (rst M le_top (s i))
  have ht : Epi (Presentation.project t) := by
    apply epi_of_lifts
    intro P y p hp
    obtain ⟨T,l,u,b,e⟩ := g.expand ((Open.up_le W).trans j) (Open.sec W M P y)
      p.val ((Open.up_mem W p).mpr hp)
    refine ⟨Open.down W T,Open.lift W l,u,fun i => ρ S (Open.cut W T) (b i),?_⟩
    apply (Open.sec W M _).injective
    change (∑ i, ρ S (Open.cut W T) (b i) •
      rst M (Open.up_mono W le_top) (rst M le_top (s i))) =
        rst M (Open.up_mono W (Open.lift W l)) (Open.sec W M P y)
    have z := congrArg (rst M (Open.cut W T)) e
    rw [rst_sum,rst_rst] at z
    refine Eq.trans ?_ z
    apply Finset.sum_congr rfl
    intro i _
    simp only [rst_smul,rst_rst]
  obtain ⟨a,ha⟩ := (Generation.epi_iff (Presentation.project t)
    (Locality.openThick D W) hw (Presentation.tuples_coherent (Open.coherent W hc))
    (Open.coherent W hm)).mp ht ((Open.sec W M ⊤).symm (rst M (Open.up_le W) x))
  change lin t le_rfl a = _ at ha
  have z : lin s le_top (show Row S I (Open.up W ⊤) from a) =
      rst M (Open.up_le W) x := by
    simp only [lin,rst_id] at ha
    have y := congrArg (Open.sec W M ⊤) ha
    rw [map_sum] at y
    exact y
  have y := congrArg (rst M (Open.up_top W)) z
  rw [lin_cut,rst_rst,rst_id] at y
  exact ⟨_,y⟩

theorem kernel_over (D : Thickening S A) (a : IsStein A)
    (hc : Oka.AnalyticSheaf.Coherent S (SheafOfModules.unit S))
    (hm : Oka.AnalyticSheaf.Coherent S M) (s : I → Oka.Transfer.Sec M ⊤) (k : IsCompact K) :
    ∃ (J : Type) (_ : Fintype J) (r : J → Row S I ⊤) (V : Opens X),
      K ⊆ (V : Set X) ∧ (∀ j, lin s le_top (r j) = 0) ∧
      ∀ (W : Opens X), W ≤ V → SteinOpen A W → ∀ x : Row S I W,
        lin s le_top x = 0 → ∃ b, mix r le_top b = x := by
  have m := Presentation.relations s hm hc
  obtain ⟨J,t,g,V,v,e⟩ := D.compact_theoremA a m k
  refine ⟨J,t,fun u => kernelInclusion (Presentation.project s) ⊤ (g u),V,v,
    fun u => kernelInclusion_condition (Presentation.project s) ⊤ (g u),?_⟩
  intro W j hw x
  exact (Presentation.kernel_rows (s := s) (solve_subopen D hc m e j hw) x).mp

end Relations

end ANNS.ChapterIV.SteinLimit
