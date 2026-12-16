module

public import ANNS.ChapterII.FlatExtensionRestriction

/-! # ANNS II.3.117. Flat bundles over arbitrary compact subsets of regular Hausdorff spaces

The restriction is an actual inverse image in the total space. An injective
orbit, for example the orbit of 1 in a complex line, detects local constancy
of each change of frames from the flat bundle isomorphism.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 200000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
namespace ANNS.ChapterII.Transition
open ANNS.AlgebraicTopology ANNS.LineClass CousinData CousinData.Flat SimplicialStars
open OrderedCech OrderedCech.Comparison OrderedCech.TopologicalComparison
variable {X : TopCat.{0}}

namespace FlatClass
open OrderedCech.Comparison.Trace
namespace Extension
open scoped Classical
variable {G F : Type} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]
    [TopologicalSpace F] [MulAction G F] [FaithfulSMul G F] [ContinuousSMul G F]
    [T3Space X] {Z : Set X} (hZ : IsCompact Z) {N M : Opens X}

include hZ in
theorem extend_bundle (L : Presented (TopCat.of Z) G F) :
    ∃ (N : Opens X) (h : Z ⊆ N) (P : Presented (TopCat.of N) G F),
      Finite P.space.Index ∧ (restrict P h).Isomorphic L := by
  obtain ⟨N,h,J,hJ,c,hc,he⟩ := extend_class hZ L.space.atlas.cocycle L.flat
  let P : Presented (TopCat.of N) G F := ⟨(Datum.mk J c).bundle F,hc⟩
  refine ⟨N,h,P,hJ,iso_of_class_eq _ _ ?_⟩
  rw [restrict_class]
  exact he

variable (v : F) (hv : Function.Injective (fun g : G ↦ g • v))
    (P : Presented (TopCat.of N) G F) (Q : Presented (TopCat.of M) G F)
    (h : Z ⊆ N) (k : Z ⊆ M)

include hZ hv in
theorem agree_bundle (e : (restrict P h).Isomorphic (restrict Q k)) :
    ∃ (O : Opens X) (_ : Z ⊆ O) (i : O ≤ N) (j : O ≤ M),
      (restrict (Z := O) P i).Isomorphic (restrict (Z := O) Q j) := by
  have ee := class_eq_of_orbit _ _ v hv e
  rw [restrict_class,restrict_class] at ee
  obtain ⟨O,ho,i,j,hi⟩ := agree_class hZ P.flat Q.flat h k ee
  refine ⟨O,ho,i,j,iso_of_class_eq _ _ ?_⟩
  rw [restrict_class,restrict_class]
  exact hi

include hZ hv in
theorem unique_bundle (L : Presented (TopCat.of Z) G F)
    (e : (restrict P h).Isomorphic L) (d : (restrict Q k).Isomorphic L) :
    ∃ (O : Opens X) (_ : Z ⊆ O) (i : O ≤ N) (j : O ≤ M),
      (restrict (Z := O) P i).Isomorphic (restrict (Z := O) Q j) :=
  agree_bundle hZ v hv P Q h k (iso_of_class_eq _ _
    ((class_eq_of_orbit _ _ v hv e).trans (class_eq_of_orbit _ _ v hv d).symm))

def ExtensionProperty (Z : Set X) (G F : Type) [CommGroup G] [TopologicalSpace G]
    [TopologicalSpace F] [MulAction G F] [FaithfulSMul G F] [ContinuousSMul G F] : Prop :=
  ∀ L : Presented (TopCat.of Z) G F,
    (∃ (N : Opens X) (h : Z ⊆ N) (P : Presented (TopCat.of N) G F),
      Finite P.space.Index ∧ (restrict P h).Isomorphic L) ∧
    ∀ {N M : Opens X} (P : Presented (TopCat.of N) G F) (Q : Presented (TopCat.of M) G F)
      (h : Z ⊆ N) (k : Z ⊆ M), (restrict P h).Isomorphic L → (restrict Q k).Isomorphic L →
      ∃ (O : Opens X) (_ : Z ⊆ O) (i : O ≤ N) (j : O ≤ M),
        (restrict (Z := O) P i).Isomorphic (restrict (Z := O) Q j)

include hZ hv in
theorem extension_property : ExtensionProperty Z G F :=
  fun L ↦ ⟨extend_bundle hZ L,fun P Q h k ↦ unique_bundle hZ v hv P Q h k L⟩

end Extension
end FlatClass
end ANNS.ChapterII.Transition
