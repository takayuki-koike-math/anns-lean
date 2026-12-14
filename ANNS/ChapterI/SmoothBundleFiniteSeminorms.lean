module

public import ANNS.ChapterI.SmoothBundleSeminorms
public import ANNS.ChapterI.FiniteCompactPieces
public import ANNS.ChapterI.CompactPartialSeminorms

/-! # Formula (28) on actual bundle sections, ANNS I.8.17

Finite compact pieces are mapped into the actual charts. The finite maximum of
all component partials up to order m is a continuous seminorm on the full smooth
section space, and its restriction separates the fixed-support space already
at order zero. Equivalence with the full Fréchet topology requires further
transition estimates and is not asserted here.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set Function Filter Topology Bundle
open scoped ContDiff Manifold

namespace ANNS.SmoothBundle.CoordinateCover
open SmoothFunctions SmoothPartials

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace M] [ChartedSpace E M]
    {r : ℕ} {B : M → Type*} [∀ x, AddCommGroup (B x)] [∀ x, Module ℂ (B x)]
    [∀ x, TopologicalSpace (B x)] [TopologicalSpace (TotalSpace (Fin r → ℂ) B)]
    [FiberBundle (Fin r → ℂ) B] [VectorBundle ℂ (Fin r → ℂ) B]
    (C : CoordinateCover (E := E) (r := r) B) {K : Set M}
    (P : FiniteCompactPieces (fun j ↦ (C.chart j).source) K)

def coordinatePiece (j : P.Index) : Set E := C.chart (P.chart j) '' P.piece j

omit [∀ x,AddCommGroup (B x)] [∀ x,Module ℂ (B x)] [VectorBundle ℂ (Fin r → ℂ) B] in
theorem coordinatePiece_compact (j : P.Index) : IsCompact (C.coordinatePiece P j) :=
  (P.compact j).image_of_continuousOn
    ((C.chart (P.chart j)).continuousOn.mono (fun _ hx ↦ (P.subset j hx).2))

omit [∀ x,AddCommGroup (B x)] [∀ x,Module ℂ (B x)] [VectorBundle ℂ (Fin r → ℂ) B] in
theorem coordinatePiece_subset (j : P.Index) :
    C.coordinatePiece P j ⊆ (C.chart (P.chart j)).target := by
  rintro _ ⟨x,hx,rfl⟩
  exact (C.chart (P.chart j)).map_source (P.subset j hx).2

variable {d : ℕ} (b : Module.Basis (Fin d) ℝ E)

def pieceComponentSeminorm (m : ℕ) (a : P.Index × Fin r) : Seminorm ℂ C.compatible :=
  (compactCMseminorm (C.chart (P.chart a.1)).open_target (C.compact (P.chart a.1))
    (C.coordinatePiece_compact P a.1) (C.coordinatePiece_subset P a.1) b m).comp
      (C.coordinateProjection (P.chart a.1) a.2).toLinearMap

/-- The exact finite maximum in ANNS formula (28). -/
def finiteCMseminorm (m : ℕ) : Seminorm ℂ C.compatible :=
  Finset.univ.sup (C.pieceComponentSeminorm P b m)

theorem finiteCMseminorm_continuous (m : ℕ) : Continuous (C.finiteCMseminorm P b m) :=
  Seminorm.continuous_finsetSup (fun a _ ↦
    (compactCMseminorm_continuous _ _ _ _ b (C.compact_locally (P.chart a.1)) m).comp
      (C.coordinateProjection (P.chart a.1) a.2).continuous)

theorem partial_le_finiteCMseminorm (f : C.compatible) (m q : ℕ) (hq : q ≤ m)
    (j : P.Index) (i : Fin r) (x : C.coordinatePiece P j) (α : MultiIndex d q) :
    ‖coordinatePartial b α (f.val (P.chart j) i).val x.val‖ ≤ C.finiteCMseminorm P b m f :=
  (partial_le_compactCMseminorm _ _ (C.coordinatePiece_compact P j)
    (C.coordinatePiece_subset P j) b (f.val (P.chart j) i) m q hq x α).trans
      (Seminorm.le_finset_sup_apply (p := C.pieceComponentSeminorm P b m)
        (x := f) (i := (j,i)) (Finset.mem_univ _))

theorem value_le_finiteCMseminorm (f : C.compatible) (m : ℕ)
    (j : P.Index) (i : Fin r) (x : C.coordinatePiece P j) :
    ‖(f.val (P.chart j) i).val x.val‖ ≤ C.finiteCMseminorm P b m f :=
  (value_le_compactCMseminorm _ _ (C.coordinatePiece_compact P j)
    (C.coordinatePiece_subset P j) b (f.val (P.chart j) i) m x).trans
      (Seminorm.le_finset_sup_apply (p := C.pieceComponentSeminorm P b m)
        (x := f) (i := (j,i)) (Finset.mem_univ _))

/-- A bound for (28) is exactly a common bound for every displayed coordinate partial. -/
theorem finiteCMseminorm_le_iff (f : C.compatible) (m : ℕ) {c : ℝ} (hc : 0 ≤ c) :
    C.finiteCMseminorm P b m f ≤ c ↔
      ∀ j : P.Index,∀ i : Fin r,∀ q ≤ m,∀ x : C.coordinatePiece P j,
        ∀ α : MultiIndex d q,‖coordinatePartial b α (f.val (P.chart j) i).val x.val‖ ≤ c := by
  constructor
  · exact fun h j i q hq x α ↦ (C.partial_le_finiteCMseminorm P b f m q hq j i x α).trans h
  · intro h
    apply Seminorm.finset_sup_apply_le hc
    rintro ⟨j,i⟩ _
    exact (compactCMseminorm_le_iff _ _ (C.coordinatePiece_compact P j)
      (C.coordinatePiece_subset P j) b (f.val (P.chart j) i) m hc).mpr (h j i)

def supportedFiniteCMseminorm (m : ℕ) : Seminorm ℂ (C.supported K) :=
  (C.finiteCMseminorm P b m).comp (C.supported K).subtype

theorem supportedFiniteCMseminorm_continuous (m : ℕ) :
    Continuous (C.supportedFiniteCMseminorm P b m) :=
  (C.finiteCMseminorm_continuous P b m).comp continuous_subtypeVal

/-- On fixed-support sections, each C^m seminorm is already a norm algebraically. -/
theorem supportedFiniteCMseminorm_eq_zero_iff (m : ℕ) (f : C.supported K) :
    C.supportedFiniteCMseminorm P b m f=0 ↔ f=0 := by
  constructor
  · intro hf
    apply Subtype.ext
    apply C.glue_injective
    funext x
    change C.globalEvaluation x f.val = C.globalEvaluation x 0
    rw [map_zero]
    by_cases hx : x ∈ K
    · obtain ⟨j,hj⟩ := mem_iUnion.mp (P.covers hx)
      have hcoord : (fun i ↦ (f.val.val (P.chart j) i).val (C.chart (P.chart j) x))=0 := by
        funext i
        apply norm_le_zero_iff.mp
        have hh := C.value_le_finiteCMseminorm P b f.val m j i
          ⟨C.chart (P.chart j) x,⟨x,hj,rfl⟩⟩
        exact hh.trans_eq hf
      change C.glue f.val x=0
      rw [C.glue_eq f.val (P.chart j) (P.subset j hj).2]
      change (C.trivialization (P.chart j)).symmₗ ℂ x _=0
      rw [hcoord,map_zero]
    · exact f.property x hx
  · rintro rfl
    exact map_zero (C.supportedFiniteCMseminorm P b m)

end ANNS.SmoothBundle.CoordinateCover
