module

public import ANNS.ChapterIII.WeierstrassCompactAround
public import ANNS.ChapterIII.WeierstrassApplication

/-! # III.2.55 on a compact manifold and on neighborhoods of compact subsets -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1500000

open scoped Classical
open Set Topology Filter ANNS.SimplicialStars
namespace ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry
open Triangulations Underlying ComplexTangent CWBridge WeierstrassLift

open ANNS.ChapterII.Ringed

variable {R : LocRingSpC} {m n : ℕ} {A K O : Set R.space}
    {B : Fin m → Set (vanishing R A).base}

theorem compact_image_family (h : IsComplexManifold R) (ha : AnalyticSubset R A)
    (hb : ∀ j, AnalyticSubset (vanishing R A).object (B j)) :
    ∃ S : Option (Fin m) → Set R.space, (∀ i, AnalyticSubset R (S i)) ∧
      S none = A ∧ (∀ j, S (some j) = (vanishing R A).j '' B j) ∧
      ∀ j, S (some j) ⊆ S none := by
  let S : Option (Fin m) → Set R.space := fun i => Option.elim i A (fun j => (vanishing R A).j '' B j)
  refine ⟨S,?_,rfl,fun _ => rfl,?_⟩
  · rintro (_ | j)
    · exact ha
    exact IdealComparison.image_analytic _ _ (finite_vanishing (example_2_31_i h) ha) (hb j)
  rintro j _ ⟨z,_,rfl⟩
  exact (support_vanishing ha).le z.property

theorem theorem_2_55_compact [CompactSpace R.space] (h : IsComplexManifold R)
    (hn : PureDim R n) (ha : AnalyticSubset R A)
    (hb : ∀ j, AnalyticSubset (vanishing R A).object (B j)) :
    Triangulates A (fun j => (vanishing R A).j '' B j) := by
  let := h.hausdorff
  choose a hd using fun x => (hn x).patch
  obtain ⟨S,hs,he,hf,hm⟩ := compact_image_family h ha hb
  have hu := forget (ComplexGeometry.induced a) hd
  obtain ⟨c,⟨T⟩,hc⟩ := real_zero_compact hu (fun i => real_zero a (hs i))
  have ht : Triangulates (S none) (fun j => S (some j)) :=
    ⟨c,h.hausdorff,T,Triangulations.compatible T (analytic_closed (hs none)) (hc none)
      (fun j => analytic_closed (hs (some j))) (fun j => hc (some j)) hm⟩
  simp only [he,hf] at ht
  exact ht

theorem theorem_2_55_around (h : IsComplexManifold R) (hn : PureDim R n)
    (ha : AnalyticSubset R A) (hb : ∀ j, AnalyticSubset (vanishing R A).object (B j))
    (hk : IsCompact K) (ho : IsOpen O) (hko : K ⊆ O) :
    ∃ V : Set R.space, IsOpen V ∧ K ⊆ V ∧ closure V ⊆ O ∧ IsCompact (closure V) ∧
      Triangulates ((Subtype.val : V → R.space) ⁻¹' A)
        (fun j => Subtype.val ⁻¹' ((vanishing R A).j '' B j)) := by
  let := h.hausdorff
  choose a hd using fun x => (hn x).patch
  obtain ⟨S,hs,he,hf,hm⟩ := compact_image_family h ha hb
  obtain ⟨V,hv,he',hd',hc,_,T,ht⟩ := real_zero_around (forget (ComplexGeometry.induced a) hd)
    hk ho hko (fun i => real_zero a (hs i)) (locallyFinite_of_finite S)
  have ht' := (ht none).triangulates (fun j => ht (some j)) (fun j => preimage_mono (hm j))
  simp only [he,hf] at ht'
  exact ⟨V,hv,he',hd',hc,ht'⟩

theorem analytic_compact_cells (h : IsComplexManifold R) (hn : PureDim R n)
    (ha : AnalyticSubset R A) (hb : ∀ j, AnalyticSubset (vanishing R A).object (B j))
    (hk : IsCompact A) :
    ∃ κ : Type, ∃ T : Triangulation A κ, Finite T.Vertex ∧ Finite T.complex.faces ∧
      ∀ j, OnFaces T (Subtype.val ⁻¹' ((vanishing R A).j '' B j)) := by
  let := h.hausdorff
  choose a hd using fun x => (hn x).patch
  obtain ⟨S,hs,_,hf,_⟩ := compact_image_family h ha hb
  obtain ⟨κ,T,ht,hc,hu⟩ := compact_atlas_cells (forget (ComplexGeometry.induced a) hd)
    hk (semianalytic_zero (real_zero a ha)) (fun i => semianalytic_zero (real_zero a (hs i)))
    (fun i => analytic_closed (hs i)) (locallyFinite_of_finite S)
  exact ⟨κ,T,ht,hc,fun j => by rw [← hf j]; exact hu (some j)⟩

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry
