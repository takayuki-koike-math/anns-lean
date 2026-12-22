module

public import ANNS.ChapterIII.KodairaOnPiece

/-! # ANNS III.2.136. Both maps of (191) on any compact complex manifold -/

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


open HolBundle.Presentation ANNS.ChapterII.Ringed.BundleSections
open ComplexTangent Bundle Atlas
open scoped CousinData.Vector Bundle
variable {X : Type} [TopologicalSpace X] {A : Atlas X} {r n m : ℕ} {U V T : Opens X}
    {x : X} {ι : Type}


open Hodge
variable {L L' : HolBundle.Object A 1}
  {M M' : HolBundle.Object (A.openAtlas U) 1} {y : U} {D : Opens U}

variable [T2Space X] [CompactSpace X] (L : HolBundle.Object A 1) (h : L.data.Metric)
    (hp : h.IsPositive)

include hp in
theorem formula_191_pure (b : A.Pure n) :
    ∃ m₀ : ℕ,∀ m ≥ m₀,Interpolates (HolBundle.Line.power L m) := by
  cases n with
  | zero =>
    let _ := discrete_of_pure b
    exact ⟨0,fun _ _ => formula_191_discrete _⟩
  | succ n => exact formula_191_positive b L h hp

include hp in
theorem formula_191_piece (n : ℕ) :
    ∃ m₀ : ℕ,∀ m ≥ m₀,OnPiece (HolBundle.Line.power L m) (Kodaira.piece A n) := by
  let _ : CompactSpace (Kodaira.piece A n) :=
    isCompact_iff_compactSpace.mp (Kodaira.piece_closed A n).isCompact
  obtain ⟨m₀,hm⟩ := formula_191_pure (Kodaira.restriction L n)
    (LocalIsomorphism.metric h (Kodaira.localMap A n))
    (LocalIsomorphism.positive h (Kodaira.localMap A n) hp) (Kodaira.piece_pure A n)
  exact ⟨m₀,fun m h' => ((AlongOpen.ofPull L (Kodaira.piece A n)).power m).onPiece
    (Kodaira.piece_closed A n) (hm m h')⟩

include hp in
/-- ANNS v1.2, III.2.136, (191). All sufficiently high powers separate any
two points and have surjective first-jet evaluation at each point, in any
holomorphic frame. Different connected components may have different dimensions. -/
theorem formula_191 :
    ∃ m₀ : ℕ,∀ m ≥ m₀,Interpolates (HolBundle.Line.power L m) := by
  choose k hk using formula_191_piece L h hp
  obtain ⟨m₀,hm₀⟩ := ((Kodaira.finite_range A).image k).bddAbove
  exact ⟨m₀,fun m hm => from_pieces (fun x => hk (A.dim x) m
    ((hm₀ (show k (A.dim x) ∈ k '' range A.dim from ⟨_,⟨x,rfl⟩,rfl⟩)).trans hm))⟩

end KodairaEmbedding

end ANNS.ChapterIII.ComplexGeometry
