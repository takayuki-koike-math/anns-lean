module

public import ANNS.ChapterIII.DolbeaultHarmonicIso
public import ANNS.ChapterIII.HodgeKernelEnergy

/-! # ANNS V.4.7. A global correction from the two Dolbeault Laplacians -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2600000
set_option synthInstance.maxHeartbeats 220000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
namespace ANNS.ChapterIII.FlatPrimitive

set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 6800
open ANNS ANNS.ChapterII ComplexGeometry HolBundle Presentation Dolbeault ComplexTangent
open scoped Bundle ContDiff Manifold Topology
variable {X : Type} [TopologicalSpace X] {A : Atlas X}
variable {n r p q : ℕ} {J : Type} {U : J → Opens X} {W T : Opens X}
variable {V : X → Type} [∀ x, AddCommGroup (V x)] [∀ x, Module ℂ (V x)]
    [TopologicalSpace (Bundle.TotalSpace (H r) V)]
variable {P : Presentation A V r}
open Hodge ANNS.NonnegativeCohomology
variable {b : A.Pure n} (g : Fundamental.Metric b) (u : P.IsUnitaryFlat)
variable [CompactSpace X] [T2Space X]

theorem closed_harmonic (hg : g.Kahler) (ξ : harmonic g u.metric p q) :
    hol u.metric ⊤ (P.asMixed ⊤ p q ξ.val) = 0 := by
  apply ((hol_kernel g u.metric _).mp ?_).1
  rw [← flat_boxes g u hg]
  have e : laplace g u.metric ⊤ p q ξ.val = 0 := ξ.property
  exact Subtype.ext (congrArg (fun w : P.Form ⊤ p q => w.val) e)

theorem harmonic_correction (hg : g.Kahler) (η : P.Form ⊤ p (q+1))
    (hη : P.dbar ⊤ p (q+1) η = 0) :
    ∃ v : P.Form ⊤ p q, hol u.metric ⊤ (P.asMixed ⊤ p (q+1) (η - P.dbar ⊤ p q v)) = 0 := by
  let z : cycles (P.dbar ⊤ p) (q+1) := ⟨η,hη⟩
  let projClass := classOf (P.dbar ⊤ p) (fun _ w => P.dbar_square w) (q+1)
  obtain ⟨ξ,hξ,_⟩ := unique_harmonic g u.metric p (q+1) (projClass z)
  let y : cycles (P.dbar ⊤ p) (q+1) := ⟨ξ.val,harmonic_closed g u.metric p (q+1) ξ⟩
  have e : projClass z = projClass y := hξ.symm
  change Submodule.Quotient.mk z = Submodule.Quotient.mk y at e
  have m : z - y ∈ boundaries (P.dbar ⊤ p) (fun _ w => P.dbar_square w) (q+1) :=
    (Submodule.Quotient.eq _).mp e
  rw [denominator_succ] at m
  obtain ⟨v,hv⟩ := m
  have ev : P.dbar ⊤ p q v = η - ξ.val := congrArg Subtype.val hv
  refine ⟨v,?_⟩
  rw [ev,sub_sub_cancel]
  exact closed_harmonic g u hg ξ

end ANNS.ChapterIII.FlatPrimitive
