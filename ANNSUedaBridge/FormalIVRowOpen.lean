module

public import ANNSUedaBridge.FormalIVRowThick

/-! # ANNS IV.2.14. Analytic relations extending to the given open neighbourhood -/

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

open Oka.Grauert (cut)

theorem open_kernel (D : Thickening S A) (a : SteinOpen A U)
    (hc : Oka.AnalyticSheaf.Coherent S (SheafOfModules.unit S))
    (hm : Oka.AnalyticSheaf.Coherent S M)
    (s : I → Oka.Transfer.Sec M U) (k : IsCompact K) (i : K ⊆ (U : Set X)) :
    ∃ (J : Type) (_ : Fintype J) (r : J → Row S I U) (V : Opens X) (j : V ≤ U),
      K ⊆ (V : Set X) ∧ (∀ t, lin s le_rfl (r t) = 0) ∧
      ∀ (W : Opens X) (l : W ≤ V), SteinOpen A W → ∀ x : Row S I W,
        lin s (l.trans j) x = 0 → ∃ b, mix r (l.trans j) b = x := by
  let _ : LocallyCompactSpace U := U.isOpen.locallyCompactSpace
  let t (u : I) := (Open.sec U M ⊤).symm (rst M (Open.up_le U) (s u))
  let C : Set U := Subtype.val ⁻¹' K
  have d : IsCompact C := by
    apply IsEmbedding.subtypeVal.isCompact_iff.mpr
    rwa [show Subtype.val '' C = K from
      image_preimage_eq_of_subset (by rwa [Subtype.range_val])]
  obtain ⟨J,q,G,P,u,r,g⟩ := kernel_over (Locality.openThick D U) a
    (Open.coherent U hc) (Open.coherent U hm) t d
  let z (b : J) : Row S I (Open.up U ⊤) := G b
  refine ⟨J,q,fun b => cut (Open.up_top U) (z b),Open.up U P,Open.up_le U,
    fun x hx => (Open.up_mem U ⟨x,i hx⟩).mpr (u hx),?_,?_⟩
  · intro b
    have e : lin s (Open.up_le U) (z b) = 0 := by
      have y := congrArg (Open.sec U M ⊤) (r b)
      simp only [lin,rst_id,map_sum,map_zero] at y
      exact y
    have v := congrArg (rst M (Open.up_top U)) e
    rw [lin_cut,rst_zero] at v
    exact v
  intro W l hw x he
  let j := l.trans (Open.up_le U)
  let T := Open.down U W
  let f := Open.cut U W
  let w := Open.down_le U j
  let x' : Row (Open.ring U S) I T := cut (R := S) f x
  have eq : lin t (le_top (a := T)) x' = 0 := by
    have b : Open.sec U M T (lin t (le_top (a := T)) x') = rst M f (lin s j x) := by
      rw [lin_cut,lin,map_sum]
      change (∑ u, ρ S f (x u) • rst M (Open.up_mono U le_top)
        (rst M (Open.up_le U) (s u))) = _
      simp only [rst_rst,lin,Oka.Grauert.cut]
      rfl
    rw [← (Open.sec U M T).map_eq_zero_iff,b,he,rst_zero]
  obtain ⟨b,hb⟩ := g T (Open.lift U l) (Presentation.down_stein j hw) x' eq
  change mix z (Open.up_mono U (le_top (a := T))) b = cut f x at hb
  refine ⟨cut w b,?_⟩
  have e := congrArg (cut w) hb
  rw [mix_cut,cut_cut,cut_id] at e
  funext v
  simpa only [mix,Oka.Grauert.cut,Oka.Transfer.rr] using congrFun e v

end Relations

end ANNS.ChapterIV.SteinLimit
