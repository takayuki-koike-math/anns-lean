module

public import ANNSUedaBridge.JetCohomologyAcyclic
public import ANNSUedaBridge.JetCohomologyDimension

/-! # ANNS IV.2.28. One Leray cover for all stages and for their limit -/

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

open Intrinsic JetStage
open FormalSpace.Completed ModuleTower Cartier.Pullback
open CategoryTheory.Limits
open FormalModules ANNS.ChapterIV
namespace JetCohomology

open OrderedCech OrderedCech.Comparison
attribute [local instance] OrderedCech.has_ext
variable {X Y : TopCat.{0}} {ι : Type} {R : LocRingSpC} {M N : Sh R}


open Oka.Grauert
variable {h : IsComplexSpace R} {T : StageSystem R}

/-- One cover of the ambient representative, independent of the jet order.
The termwise limit theorem (89) works for arbitrary index sets. -/
theorem cover (h : IsComplexSpace R) :
    ∃ U : R.space → Opens R.space, iSup U = ⊤ ∧ ∀ i, good h (U i) := by
  choose U _ a b using fun x : R.space => basis h (show x ∈ (⊤ : Opens R.space) from trivial)
  exact ⟨U,top_unique fun x _ => (le_iSup U x) (a x),b⟩

variable {U : ι → Opens R.space}

theorem intersection (s : ∀ i, good h (U i)) {p : ℕ} (t : Fin (p+1) → ι) :
    good h (meet (X:=R.space.toTopCat) U t) := by
  let _ := h.hausdorff
  have e : meet (X:=R.space.toTopCat) U t = Finset.univ.inf (U ∘ t) := by
    apply le_antisymm
    · exact Finset.le_inf fun i _ _ hx => hx i
    exact fun _ hx i => Finset.inf_le (f:=U ∘ t) (Finset.mem_univ i) hx
  rw [e]
  exact finite_stein _ (fun i => s (t i)) _ Finset.univ_nonempty

theorem leray_stages (a : LocalConditions h T) (hu : iSup U = ⊤) (s : ∀ i, good h (U i))
    (i : ℕᵒᵖ) : Leray ((underlying T).obj i) U :=
  ⟨hu,fun _ t _ => leray_open h (Iso.refl _) (a.vanish (intersection s t) i.unop)⟩

theorem leray_limit (a : LocalConditions h T) (hu : iSup U = ⊤) (s : ∀ i, good h (U i)) :
    Leray (limit (underlying T)) U := by
  have := preserves_towers R
  let e := (preservesLimitIso (additive R) T).symm
  exact ⟨hu,fun _ t _ => leray_open h e (limit_vanishes a (intersection s t))⟩

end JetCohomology
end ANNS.ChapterIV.SteinLimit
