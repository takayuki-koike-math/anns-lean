module

public import ANNS.ChapterIII.KodairaGerms

/-! # ANNS III.2.136. Surjectivity of the quotient map and the second map of (191) -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
namespace ANNS.ChapterIII.ComplexGeometry

open AlgebraicGeometry ANNS.ChapterII ANNS.ChapterII.Ringed Filter Set
open scoped Topology Classical


namespace KodairaEmbedding

open RankDescent Descent ANNS.ChapterII.Ringed.Descent.Frame
open Modules MonoidalCategory HolBundle
open scoped TensorProduct
set_option maxRecDepth 4096
set_option backward.defeqAttrib.useBackward true


open HolBundle.Presentation HolBundle.Presentation.Hodge ANNS.ChapterII.Ringed.BundleSections
open ComplexTangent Bundle Atlas DefiningIdeal
open scoped CousinData.Vector Bundle
variable {X : Type} [TopologicalSpace X] {A : Atlas X} {r n m : ℕ} {U V T : Opens X}
    {x : X} {ι : Type} (L : HolBundle.Object A r) (J : DefiningIdeal A.object)


open QuotientCoherence (germAt germAt_res)

variable (M : HolBundle.Object A 1) [T1Space X]


theorem interpolate_residues [Finite ι] (p : ι → X) (hi : Function.Injective p)
    (W : ι → Opens X) (e : ∀ i,M.data.Frame (W i)) (hp : ∀ i,p i ∈ W i)
    (hs : J.support ⊆ Set.range p) (h₁ : H1Zero (J.tensorWith M.sheaf)) :
    Function.Surjective (fun t : sec M.sheaf ⊤ =>
      fun i => Ideal.Quotient.mk (J.atPoint (p i)) (coefficient M (e i) (hp i) t 0)) := by
  intro f
  choose a ha using fun i => Ideal.Quotient.mk_surjective (f i)
  obtain ⟨t,ht⟩ := interpolate_germs J M p hi W e hp hs h₁ a
  exact ⟨t,funext fun i => (Ideal.Quotient.eq.mpr (ht i)).trans (ha i)⟩

abbrev maximal (A : Atlas X) (x : X) := IsLocalRing.maximalIdeal (LocalRing A.object x)

theorem formula_191_jet (e : M.data.Frame T) (hx : x ∈ T)
    (hs : J.support ⊆ {x}) (hJ : J.atPoint x = maximal A x ^ 2)
    (h₁ : H1Zero (J.tensorWith M.sheaf)) :
    Function.Surjective (fun t : sec M.sheaf ⊤ =>
      Ideal.Quotient.mk (maximal A x ^ 2) (coefficient M e hx t 0)) := by
  rw [← hJ]
  intro a
  have h : J.support ⊆ Set.range (fun _ : Unit => x) := fun y hy => ⟨(),(hs hy : y = x).symm⟩
  obtain ⟨t,ht⟩ := interpolate_residues J M (fun _ : Unit => x) (fun _ _ _ => rfl)
    (fun _ => T) (fun _ => e) (fun _ => hx) h h₁ (fun _ => a)
  exact ⟨t,congrFun ht ()⟩
end KodairaEmbedding

end ANNS.ChapterIII.ComplexGeometry
