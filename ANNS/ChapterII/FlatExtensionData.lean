module

public import ANNS.ChapterII.FlatExtensionAmbient

/-! # II.3.117. Extension and eventual uniqueness for flat transition data -/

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
variable {ι κ : Type} {G : Type} [CommGroup G] [TopologicalSpace G]
    [T3Space X] {Z : Set X} (hZ : IsCompact Z)

omit [T3Space X] in
def restrictClass {N : Opens X} (c : Cocycle ι (TopCat.of N) G) (hc : c.IsFlat) (h : Z ⊆ N) :
    Global (sheaf (TopCat.of Z) G) 1 :=
  cech (X := TopCat.of Z) (c.pullback (along h)) (c.pullback_isFlat (along h) hc)

omit [T3Space X] in
theorem restrictClass_subset {D : Set X} {U : ι → Opens X}
    (h : Z ⊆ D) (hu : D ⊆ (iSup U : Opens X)) (a : A (sheaf X G) U 1)
    (ha : d (sheaf X G) U 1 a = 0) :
    cech (X := TopCat.of Z) ((onSubset hu a ha).pullback (along h))
      ((onSubset hu a ha).pullback_isFlat (along h) (onSubset_flat hu a ha)) =
        globalTrace Z (Additive G) 1 (h.trans hu) (cl a ha) := by
  exact cech_onSubset (h.trans hu) a ha

include hZ in
theorem extend_class (c : Cocycle ι (TopCat.of Z) G) (hc : c.IsFlat) :
    ∃ (N : Opens X) (h : Z ⊆ N) (J : Type) (_ : Finite J)
      (e : Cocycle J (TopCat.of N) G) (he : e.IsFlat),
      restrictClass e he h = cech c hc := by
  obtain ⟨J,hJ,U,hu,a,ha⟩ := globalTrace_surj hZ (cech c hc)
  obtain ⟨z,hz,rfl⟩ := cl_surj a
  have ht : (↑(iSup U : Opens X) : Set X) ⊆ (iSup U : Opens X) := Set.Subset.refl _
  refine ⟨iSup U,hu,J,hJ,onSubset (G := G) ht z hz,onSubset_flat ht z hz,?_⟩
  exact (restrictClass_subset (G := G) hu ht z hz).trans ha

include hZ in
theorem extend_data (c : Cocycle ι (TopCat.of Z) G) (hc : c.IsFlat) :
    ∃ (N : Opens X) (h : Z ⊆ N) (J : Type) (_ : Finite J)
      (e : Cocycle J (TopCat.of N) G) (_ : e.IsFlat)
      (D : Change (e.pullback (along h)) c (J × ι)),
      D.Compatible ∧ Flat.LocallyConstant _ _ D := by
  obtain ⟨N,h,J,hJ,e,he,hc'⟩ := extend_class hZ c hc
  exact ⟨N,h,J,hJ,e,he,change_of_cech_eq (e.pullback_isFlat (along h) he) hc hc'⟩

variable {N M : Opens X} {c : Cocycle ι (TopCat.of N) G} {e : Cocycle κ (TopCat.of M) G}
    (hc : c.IsFlat) (he : e.IsFlat) (h : Z ⊆ N) (k : Z ⊆ M)

include hZ in
theorem agree_class
    (eq : restrictClass c hc h =
      restrictClass e he k) :
    ∃ (O : Opens X) (_ : Z ⊆ O) (i : O ≤ N) (j : O ≤ M),
      restrictClass (Z := O) c hc i =
      restrictClass (Z := O) e he j := by
  unfold restrictClass at *
  rw [cech_pullback c hc,cech_pullback e he] at eq
  obtain ⟨J,hJ,T,ht,r,s,hc'⟩ := (globalTrace_eq_iff hZ _ _ _ _).mp eq
  have i : iSup T ≤ N := iSup_le fun t ↦ (r.le t).trans (ambient_le c _)
  have j : iSup T ≤ M := iSup_le fun t ↦ (s.le t).trans (ambient_le e _)
  refine ⟨iSup T,ht,i,j,?_⟩
  have ho : (↑(iSup T : Opens X) : Set X) ⊆ (iSup T : Opens X) := Set.Subset.refl _
  rw [cech_pullback c hc,cech_pullback e he,← globalTrace_refine _ ho r,
    ← globalTrace_refine _ ho s,hc']

include hZ in
theorem agree_data
    (eq : restrictClass c hc h =
      restrictClass e he k) :
    ∃ (O : Opens X) (_ : Z ⊆ O) (i : O ≤ N) (j : O ≤ M)
      (D : Change (c.pullback (along (X := X) (Z := O) (D := N) i)) (e.pullback (along (X := X) (Z := O) (D := M) j)) (ι × κ)),
      D.Compatible ∧ Flat.LocallyConstant _ _ D := by
  obtain ⟨O,ho,i,j,E⟩ := agree_class hZ hc he h k eq
  exact ⟨O,ho,i,j,change_of_cech_eq (c.pullback_isFlat (along (X := X) (Z := O) (D := N) i) hc)
    (e.pullback_isFlat (along (X := X) (Z := O) (D := M) j) he) E⟩

end Extension
end FlatClass
end ANNS.ChapterII.Transition
