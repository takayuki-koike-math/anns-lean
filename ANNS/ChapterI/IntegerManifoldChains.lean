module

public import ANNS.ChapterI.ManifoldChainComplex

/-! # Integer coefficients in the actual smooth manifold face complex

Coefficients are integers as in I.8.41. Complexification is injective and
commutes with the actual signed face boundary. In particular, its square
vanishes as an equality of integer chains, not only of integration currents.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set Function
open scoped ContDiff Manifold

namespace ANNS.IntegerManifoldChains
open ManifoldSimplexCurrents

def complexify {α : Type*} : (α →₀ ℤ) →ₗ[ℤ] (α →₀ ℂ) :=
  Finsupp.mapRange.linearMap (Int.castAddHom ℂ).toIntLinearMap

theorem complexify_apply {α : Type*} (s : α →₀ ℤ) (a : α) :
    complexify s a=(s a : ℂ) := rfl

theorem complexify_single {α : Type*} (a : α) (z : ℤ) :
    complexify (Finsupp.single a z)=Finsupp.single a (z : ℂ) := by
  classical
  ext b
  simp [complexify_apply,Finsupp.single_apply]

theorem complexify_injective {α : Type*} : Function.Injective (complexify (α := α)) := by
  intro s t h
  ext a
  have hh := congrArg (fun q : α →₀ ℂ ↦ q a) h
  simpa only [complexify_apply,Int.cast_inj] using hh

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] {n : ℕ}

abbrev Chain (n : ℕ) := NearSimplex E M n →₀ ℤ

def simplexBoundary (σ : NearSimplex E M (n+1)) : Chain (E := E) (M := M) n :=
  ∑ j : Fin (n+2),((-1 : ℤ)^j.val) • Finsupp.single (faceSimplex σ j) 1

def boundary : Chain (E := E) (M := M) (n+1) →ₗ[ℤ] Chain (E := E) (M := M) n :=
  Finsupp.linearCombination ℤ simplexBoundary

theorem boundary_single (σ : NearSimplex E M (n+1)) (z : ℤ) :
    boundary (Finsupp.single σ z)=z • simplexBoundary σ := by
  simp [boundary]

theorem complexify_simplexBoundary (σ : NearSimplex E M (n+1)) :
    complexify (simplexBoundary σ)=ManifoldSimplexCurrents.simplexBoundary σ := by
  simp only [simplexBoundary,ManifoldSimplexCurrents.simplexBoundary,map_sum,map_smul,
    complexify_single,Int.cast_one]

theorem complexify_boundary (s : Chain (E := E) (M := M) (n+1)) :
    complexify (boundary s)=chainBoundary (complexify s) := by
  classical
  induction s using Finsupp.induction_linear with
  | zero => simp
  | add s t hs ht => simp only [map_add,hs,ht]
  | single σ z =>
    rw [boundary_single,map_smul,complexify_simplexBoundary,complexify_single,chainBoundary_single]
    simp only [Int.cast_smul_eq_zsmul]

theorem boundary_square (s : Chain (E := E) (M := M) (n+2)) : boundary (boundary s)=0 := by
  apply complexify_injective
  rw [complexify_boundary,complexify_boundary,chainBoundary_square,map_zero]

theorem cycle_iff_complexify (s : Chain (E := E) (M := M) (n+1)) :
    boundary s=0 ↔ chainBoundary (complexify s)=0 := by
  rw [← complexify_boundary,← (complexify (α := NearSimplex E M n)).map_zero]
  exact complexify_injective.eq_iff.symm

abbrev Cycles (p : ℕ) := (boundary (E := E) (M := M) (n := p)).ker

def positiveBoundary (p : ℕ) : Chain (E := E) (M := M) (p+2) →ₗ[ℤ] Cycles (E := E) (M := M) p :=
  (boundary (n := p+1)).codRestrict _ (fun s ↦ boundary_square s)

abbrev Homology (p : ℕ) :=
  Cycles (E := E) (M := M) p ⧸ (positiveBoundary (E := E) (M := M) p).range

abbrev ZeroHomology :=
  Chain (E := E) (M := M) 0 ⧸ (boundary (E := E) (M := M) (n := 0)).range

end ANNS.IntegerManifoldChains
