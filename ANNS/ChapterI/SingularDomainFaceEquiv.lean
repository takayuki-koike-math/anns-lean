module

public import ANNS.ChapterI.SimplicialFaceEquiv
public import ANNS.ChapterI.SmallSingularSubcomplex

/-! # Actual singular simplices under homeomorphisms of open domains

The two ambient spaces may have different universe levels. Standard
simplex coordinates are unchanged, and every face identity is literal.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
open CategoryTheory TopologicalSpace Set Convexity
open scoped Simplicial

namespace ANNS.SingularDomains
open SmallSingular SimplicialCochains

universe u v
variable {M : Type u} {N : Type v} [TopologicalSpace M] [TopologicalSpace N]
    (W : Opens M) (V : Opens N) (f : M → N) (hf : ContinuousOn f W) (hm : MapsTo f W V)

def mapSimplex (n : ℕ) (s : (inSubset M (W : Set M) : SSet) _⦋n⦌) :
    (inSubset N (V : Set N) : SSet) _⦋n⦌ :=
  ⟨ULift.up (TopCat.ofHom ⟨fun x ↦ f (s.val.down.hom (ULift.up x.down)),
    hf.comp_continuous (s.val.down.hom.continuous.comp (continuous_uliftUp.comp continuous_uliftDown))
      (fun x ↦ (mem_inSubset_iff M W _ s.val).mp s.property (ULift.up x.down))⟩),
    (mem_inSubset_iff N V _ _).mpr (fun x ↦ hm
      ((mem_inSubset_iff M W _ s.val).mp s.property (ULift.up x.down)))⟩

theorem mapSimplex_apply (n : ℕ) (s : (inSubset M (W : Set M) : SSet) _⦋n⦌)
    (x : StdSimplex ℝ (Fin (n+1))) :
    (mapSimplex W V f hf hm n s).val.down.hom (ULift.up x)=f (s.val.down.hom (ULift.up x)) := rfl

theorem mapSimplex_face (n : ℕ) (i : Fin (n+2)) (s : (inSubset M (W : Set M) : SSet) _⦋n+1⦌) :
    mapSimplex W V f hf hm n ((inSubset M (W : Set M) : SSet).δ i s)=
      (inSubset N (V : Set N) : SSet).δ i (mapSimplex W V f hf hm (n+1) s) := by
  apply Subtype.ext
  apply ULift.ext
  apply TopCat.hom_ext
  rfl

variable (g : N → M) (hg : ContinuousOn g V) (hn : MapsTo g V W)
    (hl : ∀ x ∈ W,g (f x)=x) (hr : ∀ y ∈ V,f (g y)=y)

include hl in
theorem mapSimplex_inverse (n : ℕ) (s : (inSubset M (W : Set M) : SSet) _⦋n⦌) :
    mapSimplex V W g hg hn n (mapSimplex W V f hf hm n s)=s := by
  apply Subtype.ext
  apply ULift.ext
  apply TopCat.hom_ext
  apply ContinuousMap.ext
  intro x
  exact hl _ ((mem_inSubset_iff M W _ s.val).mp s.property x)

def faceEquiv : FaceEquiv (inSubset M (W : Set M) : SSet) (inSubset N (V : Set N) : SSet) where
  toEquiv n := {
    toFun := mapSimplex W V f hf hm n
    invFun := mapSimplex V W g hg hn n
    left_inv := mapSimplex_inverse W V f hf hm g hg hn hl n
    right_inv := mapSimplex_inverse V W g hg hn f hf hm hr n }
  face := mapSimplex_face W V f hf hm

end ANNS.SingularDomains
