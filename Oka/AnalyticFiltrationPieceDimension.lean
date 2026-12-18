module

public import Oka.AnalyticFiltrationPieceSpace
public import Oka.FibreDimensionLocalFinite

/-! Dimension on the analytic space of a stratum and the dimension of its ambient closure. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.AnalyticSpace.AnalyticFiltration
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 245000
open Transfer Stein AnalyticSheaf AnalyticSpace AnalyticSets AnalyticDimension FibreDimension Constructible
open scoped ENat
variable {X Y Z W : AnalyticSpace} {E F L K S T : Set X} {D U : Set Y}
variable {f : X ⟶ Y} {n d q : ℕ}
variable {α β : Type} {H : X → α} {G : X → β}
variable {x : X} {m : ℕ}
variable {P : AnalyticFiltration X} {i j : P.Index}

theorem closed_dimension (h : ClosedImmersion f) (x : X) :
    localDim X.A univ x = localDim Y.A (range f.base) (f.base x) := by
  have s : (univ ∩ Fiber f.base (f.base x)).Subsingleton := by
    rintro z ⟨_,a⟩ w ⟨_,b⟩
    exact h.closed.injective ((show f.base z = f.base x from a).trans
      (show f.base w = f.base x from b).symm)
  obtain ⟨u,⟨_,k⟩,e⟩ := (FibreDimension.local_max (f := f) (analytic_univ X.A)
    (h.proper.comp isClosed_univ.isClosedEmbedding_subtypeVal.isProperMap)
    (mem_image_of_mem f.base (mem_univ x)) s.finite).1
  have j : u = x := h.closed.injective k
  rwa [j,image_univ] at e

theorem Stratum.dimension (A : Stratum X E L) (x : A.space) :
    localDim A.space.A univ x = localDim X.A E (A.map.base x) := by
  have h := closed_dimension A.closed x.val
  rw [A.covers] at h
  exact (localDim_restrict A.ambient.A univ (U := A.domain) x).trans h

theorem Compatible.pure (t : P.Compatible) (A : Stratum X (P.level i.1) (P.piece i)) :
    PureDim A.space.A univ (P.pieceDim i) := by
  intro x _
  exact (A.dimension x).trans (t.local_dimension (A.range_map.le (mem_range_self x)))

theorem Compatible.piece_embedding (t : P.Compatible) (A : Stratum X (P.level i.1) (P.piece i))
    (r : A.Regular) (x : A.space) :
    embeddingDimension (X := A.space) x = P.pieceDim i :=
  Nat.cast_injective (R := WithBot ℕ∞)
    (((SmoothLocus.regular_iff x).mp (r x)).symm.trans (t.pure A x trivial))
end Oka.Grauert.AnalyticSpace.AnalyticFiltration
