module

public import ANNS.ChapterIII.ComplexSpace
public import ANNS.ChapterIII.ZeroIdealModel
public import ANNS.ChapterIII.ComplexOpen

/-! # ANNS III.2.31. Global models, manifolds and the submanifold calculation -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
namespace ANNS.ChapterIII.ComplexGeometry

open AlgebraicGeometry ANNS.ChapterII ANNS.ChapterII.Ringed ComplexTangent Filter Set
open scoped Topology Manifold ContDiff Classical
open Coherence ANNS.ChapterII.SheafModules

variable {R T : LocRingSpC} {x : R.space} {U V W : Opens R.space} {n m k : ℕ}

theorem example_2_31_i (h : IsComplexManifold R) : IsComplexSpace R := by
  refine ⟨h.hausdorff,h.countable,fun p ↦ ?_⟩
  obtain ⟨n,U,V,hp,⟨e⟩⟩ := h.chart p
  refine ⟨U,hp,n,V,DefiningIdeal.zero (model V),?_,⟨e ≪≫ DefiningIdeal.zeroIso _⟩⟩
  exact DefiningIdeal.zero_coherent (Atlas.domain V).coherent

theorem manifold_iff : IsComplexManifold R ↔ IsComplexSpace R ∧ NonSingular R :=
  ⟨fun h ↦ ⟨example_2_31_i h,h.chart⟩,fun h ↦ (manifold_iff_nonSingular h.1).mpr h.2⟩

theorem example_2_31_i_submanifold {X : Type} [TopologicalSpace X]
    {A : Atlas X} {S : Set X} (h : IsSubmanifold A S) :
    (A.vanishing S).IsCoherent ∧ (A.vanishing S).support = S ∧
    (∀ p : S, Spans (A.vanish S) (h.frame p).generator) ∧
    Nonempty (h.atlas.object ≅ (A.vanishing S).object) ∧
    Nonempty ((TopCat.Sheaf.pullback CommRingCat (IsSubmanifold.j (S := S))).obj h.quotient ≅
      h.atlas.object.space.sheaf) :=
  ⟨mini_exercise_2_8_i h,Atlas.vanishing_support h.analytic,fun p ↦ (h.frame p).spans,
    ⟨h.closedIso⟩,⟨mini_exercise_2_8_ii h⟩⟩

def wholeIso (R : LocRingSpC) : R.restrict ⊤ ≅ R := by
  let i := LocRingSpC.inclusion R ⊤
  have : LocallyRingedSpace.IsOpenImmersion i.val :=
    LocallyRingedSpace.IsOpenImmersion.ofRestrict _ _
  have : LocallyRingedSpace.IsOpenImmersion (𝟙 R : R ⟶ R).val :=
    inferInstanceAs (LocallyRingedSpace.IsOpenImmersion (𝟙 R.space))
  refine LocRingSpC.sameRange i (𝟙 R) ?_
  ext y
  exact ⟨fun _ ↦ ⟨y,rfl⟩,fun _ ↦ ⟨⟨y,trivial⟩,rfl⟩⟩

theorem DefiningIdeal.model_space {V : Opens (H n)} (J : DefiningIdeal (model V))
    (hj : J.IsCoherent) : IsComplexSpace J.object := by
  let : T2Space (model V).space := (example_2_3_domain V).hausdorff
  let : SecondCountableTopology (model V).space := (example_2_3_domain V).countable
  exact ⟨inferInstanceAs (T2Space J.support),inferInstanceAs (SecondCountableTopology J.support),
    fun p ↦ ⟨⊤,trivial,n,V,J,hj,⟨wholeIso _⟩⟩⟩

end ANNS.ChapterIII.ComplexGeometry
