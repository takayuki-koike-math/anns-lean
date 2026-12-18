module

public import Oka.AnalyticFiltrationFrontier
public import Oka.AnalyticDimensionEquidimensional

/-! The boundary is a union of strictly lower-dimensional pieces; all closures have pure dimension. -/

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

def pieceDim (P : AnalyticFiltration X) (i : P.Index) : ℕ :=
  (pure_dimension X.atlas i.2.property.1.1 i.2.property.1.2.1).choose

theorem closure_pure (P : AnalyticFiltration X) (i : P.Index) :
    PureDim X.A (closure (P.piece i)) (P.pieceDim i) := by
  rw [P.closure_piece]
  exact (pure_dimension X.atlas i.2.property.1.1 i.2.property.1.2.1).choose_spec

theorem Compatible.dim_lt (t : P.Compatible)
    (w : (P.piece i ∩ closure (P.piece j)).Nonempty) (e : i ≠ j) :
    P.pieceDim i < P.pieceDim j := by
  obtain ⟨x,h,k⟩ := w
  have v := t.drop ⟨x,h,k⟩ e x
  rw [P.closure_pure i x (subset_closure h),P.closure_pure j x k,← Nat.cast_succ,Nat.cast_le] at v
  exact v

theorem Compatible.boundary (t : P.Compatible) (j : P.Index) :
    closure (P.piece j) \ P.piece j =
      ⋃ i ∈ {i : P.Index | P.pieceDim i < P.pieceDim j ∧
        P.piece i ⊆ closure (P.piece j)}, P.piece i := by
  ext x
  constructor
  · rintro ⟨a,b⟩
    obtain ⟨i,h⟩ := P.piece_cover x
    have w : (P.piece i ∩ closure (P.piece j)).Nonempty := ⟨x,h,a⟩
    exact mem_iUnion₂.mpr ⟨i,⟨t.dim_lt w (fun e => b (e ▸ h)),t.frontier w⟩,h⟩
  intro w
  obtain ⟨i,⟨d,u⟩,h⟩ := mem_iUnion₂.mp w
  exact ⟨u h,fun v => d.ne (congrArg P.pieceDim ((t.unique x).unique h v))⟩

theorem Compatible.local_dimension (t : P.Compatible) (h : x ∈ P.piece i) :
    localDim X.A (P.level i.1) x = P.pieceDim i := by
  rw [← P.closure_pure i x (subset_closure h),P.closure_piece]
  exact le_antisymm (localDim_mono X.A ((t.near h).mono fun _ v w => (v w).1))
    (localDim_mono X.A (Eventually.of_forall fun _ l => i.2.property.1.2.2 l))
end Oka.Grauert.AnalyticSpace.AnalyticFiltration
