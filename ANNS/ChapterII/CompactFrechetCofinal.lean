module

public import ANNS.ChapterII.CompactLeraySequence
public import Mathlib.Topology.MetricSpace.Pseudo.Lemmas

/-! # II.3.118. Cofinality for covers as well as neighborhoods

At each stage first impose a finite cover by balls centered in Z of
prescribed radius. A second refinement gives compact closures. The
Lebesgue number lemma then gives eventual refinement of every cover of Z.
-/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1100000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite

namespace ANNS.ChapterII.OrderedCech.Comparison.Along

universe u

variable {X : TopCat.{u}} {ι κ : Type u} {n : ℕ}

variable {Z : Set X} {F : AbSheaf X}

def CoverCofinal (P : ℕ → Stage Z F) : Prop :=
  ∀ {I : Type u} (B : I → Opens X), Z ⊆ (iSup B : Opens X) →
    ∃ m, Nonempty (Refinement B (P m).family)

theorem CoverCofinal.area {P : ℕ → Stage Z F} (hc : CoverCofinal P) (V : Opens X)
    (hv : Z ⊆ (V : Set X)) : ∃ m, (P m).area ≤ V := by
  let B := fun _ : PUnit.{u+1} ↦ V
  obtain ⟨m,⟨r⟩⟩ := hc B (fun x hx ↦ Opens.mem_iSup.mpr ⟨PUnit.unit,hv hx⟩)
  exact ⟨m,iSup_le fun j ↦ r.le j⟩

theorem smaller_of_refinement {P Q R : Stage Z F}
    (h : Smaller Q R) (s : Refinement P.family R.family) : Smaller Q P := by
  have he : R.area ≤ P.area := iSup_le fun i ↦ (s.le i).trans (le_iSup _ _)
  obtain ⟨ha,hb,r,hr⟩ := h
  exact ⟨ha,hb.trans he,s.comp r,fun i ↦ ⟨(hr i).1,(hr i).2.trans (s.le _)⟩⟩

theorem choose_small_stage {Y : Type u} [MetricSpace Y] [LocallyCompactSpace Y]
    {Z : Set Y} {F : AbSheaf (TopCat.of Y)} (hZ : IsCompact Z)
    (h : definition_3_111 (X := TopCat.of Y) Z F) (P : Stage (X := TopCat.of Y) Z F) (δ : ℝ) (hd : 0 < δ) :
    ∃ Q : Stage (X := TopCat.of Y) Z F, Smaller Q P ∧ ∀ j, ∃ z : Z, (Q.family j : Set Y) ⊆ Metric.ball z.val δ := by
  have := P.finite
  obtain ⟨T,hT⟩ := hZ.elim_finite_subcover (fun z : Z ↦ Metric.ball z.val δ)
    (fun _ ↦ Metric.isOpen_ball) (fun x hx ↦ Set.mem_iUnion.mpr ⟨⟨x,hx⟩,Metric.mem_ball_self hd⟩)
  let B : P.index × T → Opens Y := fun i ↦
    P.family i.1 ⊓ ⟨Metric.ball i.2.val.val δ,Metric.isOpen_ball⟩
  have hb : Z ⊆ (iSup B : Opens Y) := by
    intro x hx
    obtain ⟨i,hi⟩ := Opens.mem_iSup.mp (P.covers hx)
    obtain ⟨z,hz,hb⟩ := Set.mem_iUnion₂.mp (hT hx)
    exact Opens.mem_iSup.mpr ⟨(i,⟨z,hz⟩),hi,hb⟩
  obtain ⟨I,hI,U,hu,⟨r⟩,hl⟩ := h B hb
  let R : Stage (X := TopCat.of Y) Z F := ⟨I,hI,U,hu,hl⟩
  let s : Refinement (X := TopCat.of Y) P.family R.family := ⟨Prod.fst ∘ r.index,fun i ↦ (r.le i).trans inf_le_left⟩
  obtain ⟨Q,hQ,_⟩ := smaller_stage hZ h R ⊤ (fun _ _ ↦ trivial)
  refine ⟨Q,smaller_of_refinement hQ s,?_⟩
  obtain ⟨t,_⟩ := hQ.2.2
  exact fun j ↦ ⟨(r.index (t.index j)).2.val,fun _ hx ↦ (r.le _ (t.le j hx)).2⟩

theorem cover_cofinal_sequence [MetrizableSpace X] [LocallyCompactSpace X]
    (hZ : IsCompact Z) (h : definition_3_111 Z F) :
    ∃ P : ℕ → Stage Z F, (∀ m, Smaller (P (m+1)) (P m)) ∧ CoverCofinal P := by
  classical
  let : MetricSpace X := TopologicalSpace.metrizableSpaceMetric X
  choose f hf hs using fun (m : ℕ) (P : Stage Z F) ↦
    choose_small_stage (Y := X) (F := F) hZ h P (1 / ((m:ℝ)+1)) (by positivity)
  let P : ℕ → Stage Z F := Nat.rec (start h).some f
  refine ⟨P,fun m ↦ hf m (P m),?_⟩
  intro I B hb
  have hc : Z ⊆ ⋃ i, (B i : Set X) := fun x hx ↦ Set.mem_iUnion.mpr (Opens.mem_iSup.mp (hb hx))
  obtain ⟨δ,hd,he⟩ := lebesgue_number_lemma_of_metric hZ (fun i ↦ (B i).isOpen) hc
  obtain ⟨m,hm⟩ := exists_nat_one_div_lt hd
  have aux (j : (P (m+1)).index) : ∃ i, (P (m+1)).family j ≤ B i := by
    obtain ⟨z,hz⟩ := hs m (P m) j
    obtain ⟨i,hi⟩ := he z.val z.property
    exact ⟨i,hz.trans ((Metric.ball_subset_ball hm.le).trans hi)⟩
  choose ρ hρ using aux
  exact ⟨m+1,⟨⟨ρ,hρ⟩⟩⟩

end ANNS.ChapterII.OrderedCech.Comparison.Along
