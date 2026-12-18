module

public import Oka.HilbertSamuelShape
public import Oka.HilbertSamuelComparison

/-! Numerical functions of adic quotients and functorial maps between the finite-order quotients. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.HilbertSamuel
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 240000
variable {R V W U T : Type} [CommRing R] [Module ℂ R]
variable [AddCommGroup V] [Module R V] [Module ℂ V] [IsScalarTower ℂ R V]
variable [AddCommGroup W] [Module R W] [Module ℂ W] [IsScalarTower ℂ R W]
variable [AddCommGroup U] [Module R U] [Module ℂ U] [IsScalarTower ℂ R U]
variable [AddCommGroup T] [Module R T] [Module ℂ T] [IsScalarTower ℂ R T]
variable {I J : Ideal R} {d k n : ℕ}

abbrev Block (I : Ideal R) (V : Type) [AddCommGroup V] [Module R V] [Module ℂ V]
    [IsScalarTower ℂ R V] (n : ℕ) := V ⧸ adic I V (n+1)

def numbers (I : Ideal R) (V : Type) [AddCommGroup V] [Module R V] [Module ℂ V]
    [IsScalarTower ℂ R V] (n : ℕ) := Module.finrank ℂ (Block I V n)

def FiniteBlocks (I : Ideal R) (V : Type) [AddCommGroup V] [Module R V] [Module ℂ V]
    [IsScalarTower ℂ R V] : Prop := ∀ n, FiniteDimensional ℂ (Block I V n)

theorem numbers_series (h : FiniteBlocks I V) (f : I.FG) :
    HasSeries I.spanFinrank (numbers I V) := by
  let _ := h 0
  exact (shape (V := V) f le_rfl le_rfl).series

theorem numbers_law (h : FiniteBlocks I V) (f : I.FG) :
    Law (numbers I V) (poly (numbers I V)) := (numbers_series h f).poly_law

theorem maps_adic (I : Ideal R) (f : V →ₗ[R] W) (n : ℕ) :
    adic I V n ≤ (adic I W n).comap (f.restrictScalars ℂ) := by
  have t : Submodule.map f (I ^ n • (⊤ : Submodule R V)) ≤
      I ^ n • (⊤ : Submodule R W) := by
    rw [Submodule.map_smul'']
    exact Submodule.smul_mono le_rfl le_top
  exact fun _ h => t (Submodule.mem_map_of_mem h)

def mapBlock (I : Ideal R) (f : V →ₗ[R] W) (n : ℕ) :
    Block I V n →ₗ[ℂ] Block I W n :=
  (adic I V _).mapQ (adic I W _) (f.restrictScalars ℂ) (maps_adic I f _)

theorem mapBlock_mk (I : Ideal R) (f : V →ₗ[R] W) (n : ℕ) (x : V) :
    mapBlock I f n ((adic I V (n+1)).mkQ x) = (adic I W (n+1)).mkQ (f x) := rfl

theorem mapBlock_surjective (I : Ideal R) {f : V →ₗ[R] W}
    (s : Function.Surjective f) (n : ℕ) : Function.Surjective (mapBlock I f n) := by
  intro z
  obtain ⟨y,rfl⟩ := (adic I W _).mkQ_surjective z
  obtain ⟨x,rfl⟩ := s y
  exact ⟨_,mapBlock_mk I f n x⟩

theorem FiniteBlocks.quotient (h : FiniteBlocks I V) {f : V →ₗ[R] W}
    (s : Function.Surjective f) : FiniteBlocks I W := by
  intro n
  let _ := h n
  exact Module.Finite.of_surjective _ (mapBlock_surjective I s n)

theorem numbers_surjection (h : FiniteBlocks I V) {f : V →ₗ[R] W}
    (s : Function.Surjective f) : numbers I W ≤ numbers I V := by
  intro n
  let _ := h n
  exact LinearMap.finrank_le_finrank_of_surjective (mapBlock_surjective I s n)
end Oka.Grauert.HilbertSamuel
