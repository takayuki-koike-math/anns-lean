module

public import ANNS.ChapterIII.AffineNormals

/-! # A locally finite system of equations for a locally finite family of affine flats -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1000000

open Set Function Topology Filter ANNS.SimplicialStars
open scoped Classical
namespace ANNS.ChapterIII.Triangulations

variable {E J : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]


/-- A real affine subspace, including the empty one. -/
def Flat (S : Set E) : Prop :=
  ∃ P : Submodule ℝ E, ∀ x ∈ S, ∀ y, y ∈ S ↔ y - x ∈ P

theorem Flat.affine (P : AffineSubspace ℝ E) : Flat (P : Set E) :=
  ⟨P.direction,fun _ hx y => (AffineSubspace.vsub_right_mem_direction_iff_mem hx y).symm⟩

theorem Flat.linear (P : Submodule ℝ E) : Flat (P : Set E) :=
  ⟨P,fun _ hx _ => (P.sub_mem_iff_left hx).symm⟩

theorem Flat.complex {X : Type} [NormedAddCommGroup X] [NormedSpace ℂ X]
    (P : AffineSubspace ℂ X) : Flat (P : Set X) :=
  ⟨P.direction.restrictScalars ℝ,fun _ hx y =>
    (AffineSubspace.vsub_right_mem_direction_iff_mem hx y).symm⟩

variable [FiniteDimensional ℝ E] {S : Set E}

theorem Flat.equations (h : Flat S) :
    ∃ (n : ℕ) (f : Option (Fin n) → E →L[ℝ] ℝ) (b : Option (Fin n) → ℝ),
      (∀ x, x ∈ S ↔ ∀ i, f i x + b i = 0) ∧
      ∀ i x, f i x + b i = 0 → ∃ y ∈ S, ‖y‖ < 2 * ‖x‖ + 1 := by
  rcases S.eq_empty_or_nonempty with rfl|⟨a,ha⟩
  · exact ⟨0,0,fun _ => 1,by simp,by simp⟩
  obtain ⟨P,hP⟩ := h
  let : IsClosed (P : Set E) := P.isClosed_of_finiteDimensional
  obtain ⟨n,f,hf,hb⟩ := Flats.coordinates (P.mkQL a)
  have hm (x : E) : x ∈ S ↔ P.mkQL x = P.mkQL a := (hP _ ha x).trans (Submodule.Quotient.eq P).symm
  refine ⟨n,fun i => (f i).comp P.mkQL,fun i => -f i (P.mkQL a),?_,?_⟩
  · intro x
    rw [hm,hf]
    exact forall_congr' fun i => (sub_eq_zero (a := f i (P.mkQL x)) (b := f i (P.mkQL a))).symm
  intro i x hx
  have he : f i (P.mkQL x) = f i (P.mkQL a) := sub_eq_zero.mp hx
  have ht := (hb i _ he).trans (mul_le_mul_of_nonneg_left
    (Submodule.Quotient.norm_mk_le P x) zero_le_two)
  obtain ⟨y,hy,hy'⟩ := Submodule.Quotient.norm_mk_lt (P.mkQL a) zero_lt_one
  exact ⟨y,(hm y).mpr hy,hy'.trans_le (add_le_add_left ht 1)⟩

namespace Flats

open Metric

theorem walls {F : J → Set E} (hf : ∀ i, Flat (F i)) (hl : LocallyFinite F) :
    ∃ (I : Type) (f : I → E →L[ℝ] ℝ) (b : I → ℝ),
      LocallyFinite (fun i => {x | f i x + b i = 0}) ∧
      ∀ x y, SameSigns f b x y → ∀ j, x ∈ F j ↔ y ∈ F j := by
  choose n f b ha hb using fun j => (hf j).equations
  let I (j : J) := Option (Fin (n j))
  let := FiniteDimensional.proper ℝ E
  refine ⟨Sigma I,fun i => f i.1 i.2,fun i => b i.1 i.2,?_,?_⟩
  · intro x
    let R := ‖x‖ + 1
    have hu : {y : E | ‖y‖ < R} ∈ 𝓝 x :=
      (isOpen_lt continuous_norm continuous_const).mem_nhds (lt_add_one _)
    have h := hl.finite_nonempty_inter_compact (isCompact_closedBall 0 (2*R+1))
    refine ⟨_,hu,(h.sigma (t := fun j => (univ : Set (I j))) (fun _ _ => finite_univ)).subset ?_⟩
    rintro ⟨j,i⟩ ⟨y,hy,hy'⟩
    obtain ⟨z,hz,hz'⟩ := hb j i y hy
    refine ⟨⟨z,hz,?_⟩,mem_univ _⟩
    rw [mem_closedBall,dist_zero_right]
    change ‖y‖ < R at hy'
    linarith
  intro x y h j
  rw [ha j x,ha j y]
  exact forall_congr' fun i => h.zero ⟨j,i⟩

end Flats
end ANNS.ChapterIII.Triangulations
