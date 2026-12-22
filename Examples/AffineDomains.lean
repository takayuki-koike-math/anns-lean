import ANNS.ChapterIII.AffineDomains
import ANNS.ChapterIII.OpenConfigurations

/-! Applications to open subspaces, discrete sets and affine arrangements. -/

open ANNS.ChapterIII.ComplexGeometry ANNS.ChapterII.Ringed
open ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry
open ANNS.ChapterIII.Triangulations
open ANNS.ChapterIII.SteinCover.Basis.Configuration
open ANNS.SimplicialStars TopologicalSpace Set Dimension

variable {X J : Type} [TopologicalSpace X] [T2Space X] {V : Set X}

example (h : Triangulable X) (ho : IsOpen V) : Triangulable V :=
  triangulable_open h ho

example {ι : Type} (T : Triangulation X ι) (ho : IsOpen V) {S : Set X} (hs : OnFaces T S) :
    ∃ κ : Type, ∃ U : Triangulation V κ, OnFaces U (Subtype.val ⁻¹' S) := by
  obtain ⟨κ,U,hu⟩ := open_cells T ho
  exact ⟨κ,U,hs.closed.preimage continuous_subtypeVal,fun h => hs.shared (hu h)⟩

example [LocallyCompactSpace X] [SecondCountableTopology X]
    (h : Triangulable X) : Marked X := marked_of_triangulable h

variable {n m : ℕ} {R : LocRingSpC}

example {U : Set (Fin n → ℂ)} (ho : IsOpen U) : Triangulable U :=
  complex_open ho

example {U : Set (Fin n → ℂ)} (ho : IsOpen U)
    (F : Fin m → AffineSubspace ℂ (Fin n → ℂ)) :
    Triangulates (univ : Set U) (fun j => Subtype.val ⁻¹' (F j : Set (Fin n → ℂ))) :=
  complex_affine_arrangement ho F

example {U : Set (Fin n → ℂ)} (ho : IsOpen U)
    (F : J → AffineSubspace ℂ (Fin n → ℂ)) (hl : LocallyFinite (fun i => (F i : Set (Fin n → ℂ)))) :
    ∃ κ : Type, ∃ T : Triangulation U κ,
      ∀ i, OnFaces T (Subtype.val ⁻¹' (F i : Set (Fin n → ℂ))) :=
  complex_affine_cells ho.isOpenEmbedding_subtypeVal hl

example {f : J → (Fin n → ℝ) →L[ℝ] ℝ} {b : J → ℝ}
    (hf : LocallyFinite (fun i => {x | f i x + b i = 0})) :
    ∃ κ : Type, ∃ T : Triangulation (Fin n → ℝ) κ,
      ∀ i, OnFaces T {x | f i x + b i ≤ 0} := by
  obtain ⟨_,T,ht⟩ := affine_signs hf
  refine ⟨_,T,fun i => ⟨isClosed_le ((f i).continuous.add continuous_const) continuous_const,?_⟩⟩
  intro x y he hx
  exact not_lt.mp (fun h => not_lt.mpr hx (((ht he) i).1.mpr h))

example [Finite J] (h : IsComplexSpace R) (hd : ∀ p, localDim R p ≤ 1)
    {W : Opens (J → R.space)} {G : Subgroup (Equiv.Perm J)}
    (D : Space R W G) (a : Stable G W) : Triangulable D.obj.space := by
  obtain ⟨κ,T,_⟩ := open_configuration_cells h hd (F := fun _ : Fin 0 => ∅)
    (fun k => Fin.elim0 k) (locallyFinite_of_finite _) D a
  exact ⟨κ,⟨T⟩⟩
