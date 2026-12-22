module

public import ANNS.ChapterIII.WeierstrassTests
public import ANNS.ChapterIII.WeierstrassProjection
public import ANNS.ChapterIII.FiniteLiftCounts

/-! # From downstairs equations to the simultaneous fiber counts of III.2.55 -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1200000

open scoped Classical

open ANNS.RootContinuity Set ANNS.SimplicialStars
namespace ANNS.ChapterIII.Triangulations.WeierstrassLift

variable {I Y ι : Type} {n d : ℕ}

def cut (a : Y → Fin n → ℂ) (b : I → Fin d → Y → ℂ) (i : I) : Set (locus a) :=
  {x | cutValue b i x.val.1 x.val.2 = 0}

theorem root_iff (a : Y → Fin n → ℂ) (y : Y) (z : ℂ) :
    (y,z) ∈ locus a ↔ ∃ i, z = roots (a y) i := by
  have he := eval_coefficients_zero (roots (a y)) z
  rw [coefficients_roots] at he
  exact he

theorem off_count (a : Y → Fin n → ℂ) (q : ℂ → ℂ) (y : Y) :
    {x : locus a | proj a x = y ∧ q x.val.2 ≠ 0}.ncard = (active (roots (a y)) q).card := by
  rw [← Set.ncard_coe_finset]
  apply Set.BijOn.ncard_eq (f := fun x : locus a => x.val.2)
  refine ⟨?_,?_,?_⟩
  · rintro ⟨⟨u,z⟩,hz⟩ ⟨hu,hq⟩
    change u = y at hu
    subst u
    obtain ⟨i,hi⟩ := (root_iff a y z).mp hz
    exact Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨i,Finset.mem_univ _,hi.symm⟩,hq⟩
  · intro x hx w hw he
    exact Subtype.ext (Prod.ext (hx.1.trans hw.1.symm) he)
  intro z hz
  obtain ⟨hm,hq⟩ := Finset.mem_filter.mp hz
  obtain ⟨i,_,hi⟩ := Finset.mem_image.mp hm
  exact ⟨⟨(y,z),(root_iff _ _ _).mpr ⟨i,hi.symm⟩⟩,⟨rfl,hq⟩,rfl⟩

theorem total_count (a : Y → Fin n → ℂ) (y : Y) :
    ((proj a) ⁻¹' {y}).ncard = (active (roots (a y)) (fun _ => 1)).card := by
  rw [← off_count]
  congr 1
  ext x
  exact ⟨fun h => ⟨h,one_ne_zero⟩,fun h => h.1⟩

theorem cut_count (a : Y → Fin n → ℂ) (b : I → Fin d → Y → ℂ) (i : I) (y : Y) :
    (cut a b i ∩ (proj a) ⁻¹' {y}).ncard = ((proj a) ⁻¹' {y}).ncard -
      (active (roots (a y)) (cutValue b i y)).card := by
  let F := (proj a) ⁻¹' {y}
  let E := {x : locus a | proj a x = y ∧ cutValue b i y x.val.2 ≠ 0}
  have he : E ⊆ F := fun _ h => h.1
  have eq : cut a b i ∩ F = F \ E := by
    ext x
    change (cutValue b i (proj a x) x.val.2 = 0 ∧ proj a x = y) ↔
      proj a x = y ∧ ¬ (proj a x = y ∧ cutValue b i y x.val.2 ≠ 0)
    by_cases h : proj a x = y <;> simp [h]
  rw [← off_count,eq,Set.ncard_sdiff he ((finite a y).subset he)]

variable [TopologicalSpace Y] {a : Y → Fin n → ℂ} {b : I → Fin d → Y → ℂ}
    {T : Triangulation Y ι}

/-- Actual point counts, including at branch values. -/
structure Stratifies (a : Y → Fin n → ℂ) (b : I → Fin d → Y → ℂ)
    (T : Triangulation Y ι) : Prop where
  total : ∀ {y z}, Shared T y z → ((proj a) ⁻¹' {y}).ncard = ((proj a) ⁻¹' {z}).ncard
  marked : ∀ i, ∀ {y z}, Shared T y z →
    (cut a b i ∩ (proj a) ⁻¹' {y}).ncard = (cut a b i ∩ (proj a) ⁻¹' {z}).ncard

theorem stratifies_of_tests (h : ∀ t, OnFaces T {y | test a b t y = 0}) :
    Stratifies a b T := by
  have eq (s : Option I) {y z : Y} (e : Shared T y z) :
      (active (roots (a y)) (testWeight b s y)).card =
      (active (roots (a z)) (testWeight b s z)).card :=
    active_card_eq fun k => ⟨(h (s,k)).shared e,(h (s,k)).shared e.symm⟩
  have total : ∀ {y z}, Shared T y z → ((proj a) ⁻¹' {y}).ncard = ((proj a) ⁻¹' {z}).ncard := by
    intro y z e
    rw [total_count,total_count]
    exact eq none e
  refine ⟨total,?_⟩
  intro i y z e
  rw [cut_count,cut_count,total e]
  exact congrArg (_ - ·) (eq (some i) e)

theorem closed_cut (a : Y → Fin n → ℂ) (hb : ∀ i j, Continuous (b i j)) (i : I) :
    IsClosed (cut a b i) := by
  apply isClosed_eq _ continuous_const
  exact continuous_finsetSum _ fun j _ =>
    ((hb i j).comp (continuous_fst.comp continuous_subtypeVal)).mul
      ((continuous_snd.comp continuous_subtypeVal).pow _)

theorem Stratifies.lift [T2Space Y] (h : Stratifies a b T)
    (ha : Continuous a) (hb : ∀ i j, Continuous (b i j)) :
    ∃ U : Triangulation (locus a) (Finset ι × ↥(locus a)), ∀ i, OnFaces U (cut a b i) := by
  obtain ⟨U,hu⟩ := FiniteLift.count_cells (T := T) (proper ha) (isOpenMap ha) (finite a) h.total
  exact ⟨U,fun i => hu _ (closed_cut a hb i) (h.marked i)⟩

end ANNS.ChapterIII.Triangulations.WeierstrassLift
