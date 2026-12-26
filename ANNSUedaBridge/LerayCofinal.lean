module

public import ANNS.ChapterII.CompactLerayNeighborhoods
public import ANNS.ChapterIII.BumpLeray
public import ANNSUedaBridge.JetCohomologyProposition

/-! # ANNS IV.1.22. Cofinal finite Leray refinements along the centre -/

@[expose] public section
noncomputable section
open Function Set
open scoped Classical
namespace ANNS.ChapterIV.SteinLimit.NeighborhoodCohomology
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 240000
set_option maxRecDepth 5200
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option Elab.async false

open CategoryTheory Opposite AlgebraicGeometry TopologicalSpace
open ANNS.ChapterII Ringed ANNS.ChapterIII ComplexGeometry AnalyticGeometry
open Coherence QuotientCoherence
open ANNS.ChapterIV.JetTopology FormalPrinciple.Change
open FormalSpace.Completed ModuleTower Cartier.Pullback
open CategoryTheory.Limits
open FormalModules ANNS.ChapterIV
open OrderedCech OrderedCech.Comparison
attribute [local instance] OrderedCech.has_ext
open JetCohomology

variable (A : ANM) [CompactSpace A.center.space] {F : Sh A.X}


/-- A finite Stein refinement on a possibly smaller neighbourhood. Only the
centre must be compact. The original open family may have arbitrary size. -/
theorem stein_refinement {ι : Type} (B : ι → Opens A.X.space)
    (h : A.support ⊆ (iSup B : Opens A.X.space)) :
    ∃ (J : Type) (_ : Finite J) (U : J → Opens A.X.space),
      A.support ⊆ (iSup U : Opens A.X.space) ∧
      Nonempty (Refinement (X:=A.X.space.toTopCat) B U) ∧
      ∀ j, good A.complex (U j) := by
  choose a ha using fun p : A.support => Opens.mem_iSup.mp (h p.property)
  choose V inside mem stein using fun p : A.support => JetCohomology.basis A.complex (ha p)
  have cover : A.support ⊆ ⋃ p : A.support, (V p : Set A.X.space) :=
    fun x hx => Set.mem_iUnion.mpr ⟨⟨x,hx⟩,mem _⟩
  obtain ⟨s,hs⟩ := (compact_support_of_center A).elim_finite_subcover
    (fun p => (V p : Set A.X.space)) (fun p => (V p).isOpen) cover
  refine ⟨↥s,inferInstance,fun j => V j.val,?_,
    ⟨⟨fun j => a j.val,fun j => inside j.val⟩⟩,fun j => stein j.val⟩
  intro x hx
  obtain ⟨p,hp,hx'⟩ := Set.mem_iUnion₂.mp (hs hx)
  exact Opens.mem_iSup.mpr ⟨⟨p,hp⟩,hx'⟩

/-- The cofinal finite Leray refinement condition of Definition II.3.111.
The covering on the smaller neighbourhood uses the inverse image of the
given representative on its actual union. -/
theorem cofinal_leray (hF : Coherent F) :
    Along.definition_3_111 (X:=A.X.space.toTopCat) A.support ((additive A.X).obj F) := by
  intro ι _ B h
  obtain ⟨J,f,U,c,s,k⟩ := stein_refinement A B h
  refine ⟨J,f,U,c,s,?_⟩
  exact Bumping.on_union (X:=OkaSpace.analytic A.complex) (M:=F)
    ((coherent_iff_oka _).mp hF) k

end ANNS.ChapterIV.SteinLimit.NeighborhoodCohomology
