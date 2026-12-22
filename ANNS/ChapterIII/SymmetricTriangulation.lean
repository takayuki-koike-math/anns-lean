module

public import ANNS.ChapterIII.CurveProducts
public import ANNS.ChapterIII.PowerOrbit
public import ANNS.ChapterIII.BasisOrbitSpace

/-! # ANNS III.2.55 on finite symmetric powers and intermediate quotients

The orbit includes tuples with repetitions, so the action need not be free.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 220000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open Set Function Filter
open scoped Topology Classical Manifold ContDiff
namespace ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry

open AlgebraicGeometry ANNS.ChapterII ANNS.ChapterII.Ringed ComplexTangent
open SimplicialStars Triangulations

variable {R : LocRingSpC} {A : Set R.space} {m : ℕ}
    {X : Type} [TopologicalSpace X]

open ANNS.ChapterIII.SteinCover.Basis.Configuration Dimension
variable {J L : Type} {F : L → Set R.space} {G : Subgroup (Equiv.Perm J)}


namespace Symmetric

abbrev Space (G : Subgroup (Equiv.Perm J)) (X : Type) [TopologicalSpace X] :=
  Orbit G (⊤ : Opens (J → X))

def map (G : Subgroup (Equiv.Perm J)) (x : J → X) : Space G X :=
  forget G (⟨x,trivial⟩ : (⊤ : Opens (J → X)))

theorem quotient (G : Subgroup (Equiv.Perm J)) (X : Type) [TopologicalSpace X] :
    PowerOrbit G (map (X := X) G) :=
  ⟨(topology G (⊤ : Opens (J → X))).comp (Homeomorph.Set.univ _).symm.isQuotientMap,
    fun _ _ => Quotient.eq⟩

variable [Finite J]

theorem hausdorff (G : Subgroup (Equiv.Perm J)) (X : Type) [TopologicalSpace X] [T2Space X] :
    T2Space (Space G X) :=
  (show Stable G (⊤ : Opens (J → X)) from fun _ _ _ _ => trivial).relabel.hausdorff
    (topology G _)

theorem triangulated [T2Space X] [WeaklyLocallyCompactSpace X]
    (G : Subgroup (Equiv.Perm J)) (h : Triangulable X) : Triangulable (Space G X) := by
  let := hausdorff G X
  exact (quotient G X).triangulable h

theorem cells (h : IsComplexSpace R) (hd : ∀ x, localDim R x ≤ 1)
    (hf : ∀ l, AnalyticSubset R (F l)) (hl : LocallyFinite F) :
    ∃ κ : Type, ∃ U : Triangulation (Space G R.space) κ,
      ∀ B, CoordinateLocus F (map G ⁻¹' B) → OnFaces U B := by
  let := h.hausdorff
  let := remark_2_30 h
  let := hausdorff G R.space
  obtain ⟨_,T,_,ht,_⟩ := complex_curve_subordinate h hd hf hl
    (V := fun _ => univ) (fun _ => Filter.univ_mem)
  exact (quotient G R.space).cells (T := T.triangulation) fun l =>
    OnFaces.of_subcomplex (ht l)

theorem family (h : IsComplexSpace R) (hd : ∀ x, localDim R x ≤ 1)
    (hf : ∀ l, AnalyticSubset R (F l)) (hl : LocallyFinite F)
    {S : Set (Space G R.space)} {Z : Fin m → Set (Space G R.space)}
    (hs : CoordinateLocus F (map G ⁻¹' S))
    (hz : ∀ j, CoordinateLocus F (map G ⁻¹' Z j)) (he : ∀ j, Z j ⊆ S) :
    Triangulates S Z := by
  let := h.hausdorff
  let := hausdorff G R.space
  obtain ⟨_,U,hu⟩ := cells (G := G) h hd hf hl
  exact (hu S hs).triangulates (fun j => hu _ (hz j)) he

end Symmetric

theorem curve_symmetric_power [Finite J] (G : Subgroup (Equiv.Perm J))
    (h : IsComplexSpace R) (hd : ∀ x, localDim R x ≤ 1) :
    Triangulable (Orbit G (⊤ : Opens (J → R.space))) := by
  let := h.hausdorff
  let := remark_2_30 h
  exact Symmetric.triangulated G (complex_curve_triangulable h hd)

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry
