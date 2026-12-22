module

public import ANNS.ChapterIII.WeierstrassStrata

/-! # Intersections of marked root sets

Transport gives an injection in each direction on an open face. In
particular the count of real points of each cut is constant, even when
that cut is given by a polynomial with complex coefficients.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1200000

open scoped Classical

open ANNS.SimplicialStars Set
namespace ANNS.ChapterIII.Triangulations.FiniteLift
open CWBridge

variable {X Y ι : Type} [TopologicalSpace X] [TopologicalSpace Y] [T2Space X]
  {p : X → Y} {T : Triangulation Y ι}

omit [T2Space X] in
theorem same_sheet_le (h : OverFaces p T) (hf : ∀ y, (p ⁻¹' {y}).Finite) {A : Set X}
    (ha : ∀ {x w}, SameSheet p T x w → x ∈ A → w ∈ A) {y z : Y} (hyz : Shared T y z) :
    (A ∩ p ⁻¹' {y}).ncard ≤ (A ∩ p ⁻¹' {z}).ncard := by
  obtain ⟨s,hy,hz⟩ := hyz
  have hs := hy.mem (T.homeomorph y).property
  let M (u : Y) := A ∩ p ⁻¹' {u}
  let : Finite ↥(M z) := ((hf z).subset inter_subset_right).to_subtype
  have ex (x : M y) : ∃ g : Y → X, SectionOn p (stratum T s) g ∧ g y = x.val := by
    have e : p x.val = y := x.property.2
    obtain ⟨g,hg,hx⟩ := section_on_stratum h hs
      (show p x.val ∈ stratum T s by rw [e]; exact hy)
    exact ⟨g,hg,(congrArg g e.symm).trans hx⟩
  choose g hg eg using ex
  have step (x : M y) : g x z ∈ M z := by
    have ex' : p x.val = y := x.property.2
    have ez := (hg x).2 _ hz
    have same : SameSheet p T x.val (g x z) := by
      refine ⟨s,hs,?_,?_,g x,hg x,?_,?_⟩
      · rw [ex']; exact hy
      · rw [ez]; exact hz
      · rw [ex',eg]
      · rw [ez]
    exact ⟨ha same x.property.1,ez⟩
  apply Nat.card_le_card_of_injective (fun x : M y => (⟨g x z,step x⟩ : M z))
  intro x w e
  have eq := (hg x).unique (hg w) (h s hs) (stratum_preconnected hs) hz
    (show g x z = g w z from congrArg Subtype.val e)
  exact Subtype.ext ((eg x).symm.trans ((eq hy).trans (eg w)))

omit [T2Space X] in
theorem intersection_counts (h : OverFaces p T) (hf : ∀ y, (p ⁻¹' {y}).Finite)
    (hd : ∀ {y z}, Shared T y z → (p ⁻¹' {y}).ncard = (p ⁻¹' {z}).ncard)
    {A B : Set X} (ha : IsClosed A) (hb : IsClosed B)
    (ca : ∀ {y z}, Shared T y z → (A ∩ p ⁻¹' {y}).ncard = (A ∩ p ⁻¹' {z}).ncard)
    (cb : ∀ {y z}, Shared T y z → (B ∩ p ⁻¹' {y}).ncard = (B ∩ p ⁻¹' {z}).ncard)
    {y z : Y} (he : Shared T y z) :
    (A ∩ B ∩ p ⁻¹' {y}).ncard = (A ∩ B ∩ p ⁻¹' {z}).ncard := by
  have hm : ∀ {x w}, SameSheet p T x w → x ∈ A ∩ B → w ∈ A ∩ B :=
    fun hx hx' => ⟨hx.marked h hf hd ha ca hx'.1,hx.marked h hf hd hb cb hx'.2⟩
  exact le_antisymm (same_sheet_le h hf hm he) (same_sheet_le h hf hm he.symm)

end ANNS.ChapterIII.Triangulations.FiniteLift

namespace ANNS.ChapterIII.Triangulations.WeierstrassLift
open FiniteLift

variable {Y I ι : Type} [TopologicalSpace Y] [T2Space Y] {n d : ℕ}
    {a : Y → Fin n → ℂ} {b : I → Fin d → Y → ℂ} {T : Triangulation Y ι}

def realPart (a : Y → Fin n → ℂ) : Set (locus a) := {x | star x.val.2 = x.val.2}

omit [T2Space Y] in
theorem closed_realPart (a : Y → Fin n → ℂ) : IsClosed (realPart a) :=
  isClosed_eq (continuous_snd.comp continuous_subtypeVal).star
    (continuous_snd.comp continuous_subtypeVal)

theorem Stratifies.real_cuts (h : Stratifies a b T) (ha : Continuous a)
    (hb : ∀ i j, Continuous (b i j))
    (hr : ∀ y z, (y,z) ∈ locus a → (y,star z) ∈ locus a)
    (i : I) {y z : Y} (he : Shared T y z) :
    (realPart a ∩ cut a b i ∩ (proj a) ⁻¹' {y}).ncard =
    (realPart a ∩ cut a b i ∩ (proj a) ⁻¹' {z}).ncard :=
  intersection_counts (over_faces_of_count (proper ha) (isOpenMap ha) (finite a) h.total)
    (finite a) h.total (closed_realPart a) (closed_cut a hb i)
    (real_sheets ha hr h.total) (h.marked i) he

theorem Stratifies.with_real (h : Stratifies a b T) (ha : Continuous a)
    (hb : ∀ i j, Continuous (b i j))
    (hr : ∀ y z, (y,z) ∈ locus a → (y,star z) ∈ locus a) :
    ∃ R : Triangulation (locus a) (Finset ι × ↥(locus a)),
      OnFaces R (realPart a) ∧ ∀ i, OnFaces R (cut a b i) := by
  obtain ⟨R,hu⟩ := count_cells (T := T) (proper ha) (isOpenMap ha) (finite a) h.total
  exact ⟨R,hu _ (closed_realPart a) (real_sheets ha hr h.total),
    fun i => hu _ (closed_cut a hb i) (h.marked i)⟩

end ANNS.ChapterIII.Triangulations.WeierstrassLift
