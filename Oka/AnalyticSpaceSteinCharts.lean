module

public import Oka.AnalyticSpaceSteinDirect
public import Oka.EvaluatedSpace
public import Oka.EvaluatedSquareLifting

/-! Comparison of the proper image model with the ambient quotient on the full sheaves of rings. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.AnalyticSpace
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf StalkRing RegularSequence AnalyticChart


namespace SteinModel
variable {W X Y Z : AnalyticSpace}
variable {q : X ⟶ W} {k : W ⟶ Y} {f : X ⟶ Y}
variable {I : Type}
variable {V : Opens Y} {s : I → Coeff X.R (pre f.base V)}
variable (M : Piece f V s) {j : TopCat.of M.K ⟶ TopCat.of (middle f)}
variable (w : M.q.base ≫ j = M.a.base ≫ projection f)

namespace Piece

include w in
theorem over (z : M.K) : M.l.base z = base f (j z) := by
  obtain ⟨x,rfl⟩ := M.quotient.surjective z
  rw [Evaluated.square_point w]
  exact base_apply M.triangle x

include w in
theorem inside (z : M.K) : base f (j z) ∈ V := by
  obtain ⟨x,rfl⟩ := M.quotient.surjective z
  rw [Evaluated.square_point w]
  exact M.lands (show x ∈ (⊤ : Opens M.L) from trivial)

theorem triangle_le (P : Opens Y) :
    pre M.q.base (pre M.l.base P) ≤ pre M.a.base (pre f.base P) := by
  intro x hx
  change f.base (M.a.base x) ∈ P
  rw [show f.base (M.a.base x) = M.l.base (M.q.base x) from (base_apply M.triangle x).symm]
  exact hx

variable [Fintype I]

theorem lifts (h : IsProperMap f.base) (g : Generates f V s) :
    Evaluated.Lifts (j := j) M.q.lift.σ (Evaluated.square (W := middle f) (p := projection f) M.a.lift.σ w) := by
  let _ := hausdorff f h
  exact Evaluated.square_lifts (W := middle f) (p := projection f) M.a.lift.σ w (k := base f) (u := f.lift.σ) g
    (finite f h) (M.inside w) (M.over w) M.l.lift.σ M.detects M.triangle_le
    (fun P c => pull_of_eq M.triangle P (M.triangle_le P) c) M.lands M.contains

theorem compatible (h : IsProperMap f.base) (g : Generates f V s)
    (a : Topology.IsOpenEmbedding j) (b : ∀ z, projection f z ∈ range j → z ∈ range M.a.base) :
    Evaluated.Compatible M.K.T (values f h) (M.lifts w h g).arrow where
  embedding := a
  sections _ u := (M.lifts w h g).bijective (Evaluated.square_bijective (W := middle f) (p := projection f) M.a.lift.σ w b M.chart u)
  values := (M.lifts w h g).values M.quotient.surjective M.a.values M.q.values (first_values f h)

theorem scalar (h : IsProperMap f.base) (g : Generates f V s) (z : ℂ) :
    pull (f := j) (M.lifts w h g).arrow (⊤ : Opens (middle f)) (constants f z) = M.K.scalars z :=
  (M.lifts w h g).constant ((M.a.constants z).trans (M.q.constants z).symm)

omit [Fintype I] in
include w in
theorem covers (x : middle f) (u : base f x ∈ V) : x ∈ range j := by
  obtain ⟨y,rfl⟩ := (SteinFactor.quotient f.base).surjective x
  have t : y ∈ range M.a.base := M.image.ge u
  obtain ⟨b,rfl⟩ := t
  exact ⟨M.q.base b,Evaluated.square_point w b⟩

end Piece

theorem cover (f : X ⟶ Y) (h : IsProperMap f.base) :
    Evaluated.Covered (values f h) (constants f) := by
  intro x
  obtain ⟨V,hv,I,fi,s,g⟩ := generators f h (base f x)
  obtain ⟨N⟩ := on_domain f h V s
  have u : Generates f V s := g
  obtain ⟨k,a,w,b⟩ := N.identify h u
  exact ⟨N.K,k,(N.lifts w h u).arrow,N.compatible w h u a b,N.scalar w h u,N.covers w x hv⟩
end SteinModel
end Oka.Grauert.AnalyticSpace
