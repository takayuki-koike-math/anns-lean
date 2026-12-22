module

public import ANNS.ChapterIII.AffineGrid

/-! # Simultaneous triangulation for locally finite real affine tests -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1000000

open Set Function Topology Filter ANNS.SimplicialStars
open scoped Classical
namespace ANNS.ChapterIII.Triangulations

variable {E J : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]


variable {f : J → E →L[ℝ] ℝ} {b : J → ℝ} {x y : E}
    {V : Set E} [FiniteDimensional ℝ E]

def SameSigns (f : J → E →L[ℝ] ℝ) (b : J → ℝ) (x y : E) :=
  ∀ i, (0 < f i x + b i ↔ 0 < f i y + b i) ∧ (f i x + b i < 0 ↔ f i y + b i < 0)

omit [FiniteDimensional ℝ E] in
theorem SameSigns.zero (h : SameSigns f b x y) (i : J) :
    f i x + b i = 0 ↔ f i y + b i = 0 := by
  obtain ⟨hp,hn⟩ := h i
  rw [le_antisymm_iff,le_antisymm_iff]
  exact and_congr (not_lt.symm.trans (hp.not.trans not_lt)) (not_lt.symm.trans (hn.not.trans not_lt))

omit [FiniteDimensional ℝ E] in
theorem Walls.same {I : Type} {C : Walls E I}
    (he : ((Walls.both f b).combine C).code x = ((Walls.both f b).combine C).code y) :
    SameSigns f b x y := by
  intro i
  have hi := Set.ext_iff.mp (congrArg Subtype.val he)
  refine ⟨hi (Sum.inl (Sum.inl i)),?_⟩
  have hn := hi (Sum.inl (Sum.inr i))
  change 0 < -f i x + -b i ↔ 0 < -f i y + -b i at hn
  rw [← neg_add,← neg_add,neg_pos,neg_pos] at hn
  exact hn

theorem affine_signs (hf : LocallyFinite (fun i => {x | f i x + b i = 0})) :
    ∃ κ : Type, ∃ T : Triangulation E κ,
      ∀ {x y}, Shared T x y → SameSigns f b x y := by
  let e := (Module.finBasis ℝ E).equivFunL
  have h := Walls.grid_regular e (Walls.both_finite hf)
  obtain ⟨T,ht⟩ := h.triangulate
  exact ⟨_,T,fun he => Walls.same (ht.shared he)⟩

theorem open_affine_signs (hf : LocallyFinite (fun i => {x | f i x + b i = 0})) (hv : IsOpen V) :
    ∃ κ : Type, ∃ T : Triangulation V κ,
      ∀ {x y : V}, Shared T x y → SameSigns f b x.val y.val := by
  obtain ⟨_,U,hu⟩ := affine_signs hf
  obtain ⟨_,T,ht⟩ := open_cells U hv
  exact ⟨_,T,fun he => hu (ht he)⟩

theorem normed_open (hv : IsOpen V) : Triangulable V := by
  obtain ⟨_,T,_⟩ := open_affine_signs (f := fun _ : Unit => 0) (b := fun _ => 0)
    (locallyFinite_of_finite _) hv
  exact ⟨_,⟨T⟩⟩

end ANNS.ChapterIII.Triangulations
