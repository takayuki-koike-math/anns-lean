module

public import ANNSUedaBridge.FormalIVSignsPropagation
public import ANNS.ChapterIII.DomainComparison
public import ANNS.ChapterIII.ClosedGermImage
public import ANNS.ChapterIII.RealZeroEquation
public import ANNS.ChapterIII.AnalyticGermTest
public import ANNSUedaBridge.FormalSpaceDefinition

/-! # ANNS IV.2.14. The real analytic equation of a complex analytic germ -/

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

namespace Frisch
variable {R : LocRingSpC} {K : Set R.space} {x y : R.space}
variable {U V W : Opens R.space} {m n : ℕ} {I : Type}

open Along ComplexTangent Branches

theorem model_signs {D : Opens (H n)} {p : D} {A : Set D}
    (a : Analytic (model D) p (setGerm (model D) p A)) :
    SignsAt (Subtype.val '' A) p.val := by
  obtain ⟨V,u,r,s,k⟩ := equations_iff.mp a
  let U : Opens D := V
  let t : Fin r → (Atlas.domain D).Ring U := s
  choose g hg eq using fun i => (Atlas.domain_section_iff (V := D) (W := U)
    (t i).val).mp (t i).property
  have q (i) : AnalyticAt ℂ (g i) p.val := hg i _ ⟨p,u,rfl⟩
  apply signs_zero (fun _ : Unit => RealEquation.squares g) (fun _ => RealEquation.analytic q)
  have o := D.isOpen.isOpenEmbedding_subtypeVal.isOpenMap (U : Set D) U.isOpen
  filter_upwards [o.mem_nhds (mem_image_of_mem _ (show p ∈ U from u))] with y hy
  obtain ⟨z,hz,rfl⟩ := hy
  rw [image_iff Subtype.val_injective]
  simp only [forall_const,RealEquation.zero_iff]
  refine (k ⟨z,hz⟩).trans (forall_congr' fun i => ?_)
  rw [eq i ⟨z,hz⟩,Atlas.value (A := Atlas.domain D) (t i) ⟨z,hz⟩]

end Frisch

end ANNS.ChapterIV.SteinLimit
