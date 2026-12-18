module

public import Oka.DepthBound
public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat

/-! The depth inequalities for ordinary linear maps in the short exact sequence. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Depth
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 198000
open RingTheory Sequence IsLocalRing
open scoped ENat
variable {R : Type} [CommRing R] [IsNoetherianRing R] [IsLocalRing R]
variable {M N V L : Type} [AddCommGroup M] [Module R M] [Module.Finite R M]
variable [AddCommGroup N] [Module R N] [Module.Finite R N]
variable [AddCommGroup V] [Module R V] [Module.Finite R V]
variable [AddCommGroup L] [Module R L] [Module.Finite R L]
variable {p q I : Ideal R} {n k d : ℕ} {x : R} {l : List R}

open CategoryTheory
variable {f : M →ₗ[R] N} {g : N →ₗ[R] L}

omit [IsNoetherianRing R] [IsLocalRing R] [Module.Finite R M] [Module.Finite R N]
    [Module.Finite R L] in
theorem short (u : Function.Injective f) (a : Function.Exact f g) (v : Function.Surjective g) :
    (ModuleCat.shortComplexOfCompEqZero f g a.linearMap_comp_eq_zero).ShortExact := by
  let S := ModuleCat.shortComplexOfCompEqZero f g a.linearMap_comp_eq_zero
  let _ : Mono S.f := (ModuleCat.mono_iff_injective S.f).mpr u
  let _ : Epi S.g := (ModuleCat.epi_iff_surjective S.g).mpr v
  exact ShortComplex.ShortExact.mk
    ((ShortComplex.ShortExact.moduleCat_exact_iff_function_exact S).mpr a)

omit [IsNoetherianRing R] [Module.Finite R M] [Module.Finite R N] [Module.Finite R L] in
theorem inequalities (u : Function.Injective f) (a : Function.Exact f g) (v : Function.Surjective g) :
    min (value R N) (value R M - 1) ≤ value R L ∧
    min (value R N) (value R L + 1) ≤ value R M ∧
    min (value R M) (value R L) ≤ value R N := by
  let C := ModuleCat.of R (Shrink.{0} (R ⧸ maximalIdeal R))
  have t := short u a v
  exact ⟨C.depth_min_snd_fst_sub_one_le_trd_right _ t,
    C.depth_min_snd_trd_add_one_le_fst_right _ t,C.depth_min_fst_trd_le_snd_right _ t⟩

omit [IsNoetherianRing R] [Module.Finite R M] [Module.Finite R N] [Module.Finite R L] in
theorem cokernel (u : Function.Injective f) (a : Function.Exact f g) (v : Function.Surjective g)
    (h : (n : ℕ∞) ≤ value R N) (t : (n+1 : ℕ∞) ≤ value R M) :
    (n : ℕ∞) ≤ value R L := by
  apply le_trans _ (inequalities u a v).1
  have e := tsub_le_tsub_right t (1 : ℕ∞)
  rw [← ENat.natCast_one,← ENat.natCast_add,← ENat.natCast_sub,Nat.add_sub_cancel] at e
  exact le_min h e
end Oka.Grauert.Depth
