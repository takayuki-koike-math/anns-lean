module

public import ANNSUedaBridge.JetRestrictionAugment

/-! # ANNS IV.2.27, IV.2.30. Enlargement to an ambient Stein cover without changing the supported classes -/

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
open FormalSpace
variable {J : DefiningIdeal R} {P : Sh R} {m n : ℕ}
attribute [local instance] centerModule jetModule formalModule
open Oka.Grauert.Serre
variable {κ : Type} {U : ι → Opens R.space}


/-- A family of ambient Stein opens containing the marked locus in its union. -/
structure Panels (h : IsComplexSpace R) (J : DefiningIdeal R)
    (U : ι → Opens R.space) : Prop where
  covers : J.support ⊆ (iSup U : Opens R.space)
  stein : ∀ i, good h (U i)

variable {h : IsComplexSpace R} {V : κ → Opens R.space}

theorem outside (b : Panels h J U) :
    ∃ V : (J.supportᶜ : Set R.space) → Opens R.space,
      (∀ k, (V k : Set R.space) ⊆ J.supportᶜ) ∧
      iSup (Sum.elim U V) = ⊤ ∧ ∀ i, good h (Sum.elim U V i) := by
  let W : Opens R.space := ⟨J.supportᶜ,J.closed.isOpen_compl⟩
  choose V l t s using fun x : (J.supportᶜ : Set R.space) =>
    basis h (show x.val ∈ W from x.property)
  refine ⟨V,l,top_unique ?_,Sum.rec b.stein s⟩
  intro x _
  by_cases c : x ∈ J.support
  · exact (iSup_le fun i => le_iSup (Sum.elim U V) (Sum.inl i) :
      iSup U ≤ iSup (Sum.elim U V)) (b.covers c)
  exact le_iSup (Sum.elim U V) (Sum.inr ⟨x,c⟩) (t ⟨x,c⟩)

theorem ambient_leray (a : iSup U = ⊤) (s : ∀ i, good h (U i))
    (k : Coherent M) : Leray ((additive R).obj M) U :=
  ⟨a,fun _ t _ => leray_open h (Iso.refl _) (vanishes (intersection s t) k)⟩

theorem no_sections (h : IsComplexSpace R) (hj : J.IsCoherent) (hm : Coherent M)
    (n : ℕ) (v : ∀ k, (V k : Set R.space) ⊆ J.supportᶜ)
    (k : κ) (W : Opens R.space) (l : W ≤ V k)
    (s : S ((additive R).obj (Powers.quotient J M n)).obj W) : s = 0 := by
  apply sec_ext (M:=Powers.quotient J M n) (B:=W)
  intro x b
  exact (off_zero h hj hm n (v k (l b)) _).trans (off_zero h hj hm n (v k (l b)) _).symm

end JetCohomology
end ANNS.ChapterIV.SteinLimit
