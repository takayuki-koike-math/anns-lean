module

public import Oka.HyperUpper
public import Oka.HyperJump

/-! Grauert vanishing bounds for bounded complexes, locally uniform over all complexes and upper bounds. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite CategoryTheory.Limits Oka.Transfer Oka.AnalyticSheaf Oka.Stein Oka.Grauert Oka.Grauert.Hyper Oka Oka.Grauert.Ringed
open scoped Classical
namespace Oka.Grauert.Ringed.IsComplexSpace
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 158000
universe w w'
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {R : TopCat.Sheaf RingCat.{0} (TopCat.of X)}
variable {S : TopCat.Sheaf RingCat.{0} (TopCat.of Y)}
variable {d : ℂ →+* Coeff R ⊤} {c : ℂ →+* Coeff S ⊤}
variable {f : TopCat.of X ⟶ TopCat.of Y} {σ : Arrow R S f}
variable (a : IsComplexSpace R d) (b : IsComplexSpace S c) (m : ComplexMap σ d c)
variable [HasDerivedCategory.{w} (SheafOfModules.{0} R)]
variable [HasDerivedCategory.{w'} (SheafOfModules.{0} S)]
variable (K : DerivedCategory.Plus (SheafOfModules.{0} R))
open scoped ENat
open AnalyticDimension

include a b m in
theorem hyper_vanish_support (u n : ℤ) [K.IsLE u]
    (p : ∀ i, ProperSupport f (coh K i)) (s : ∀ i, SeparatedOnSupport f (coh K i))
    (t : ∀ i, Coherent R (coh K i)) {d : ℕ}
    (l : ∀ i ≤ u, ∀ x, a.fibreModuleDim b m (coh K i) x ≤ d) (e : u + d < n) :
    IsZero ((derivedH (direct σ) n).obj K) :=
  Hyper.vanish (direct σ) K u n
    (fun i q r v => a.vanish b m (p i) (s i) (t i) (l i r) (by omega))

variable [T2Space X] (p : IsProperMap f)
include a b m p

theorem hyper_vanishing (u n : ℤ) [K.IsLE u] (t : ∀ i, Coherent R (coh K i)) {d : ℕ}
    (l : ∀ x, a.relativeDim b (σ := σ) x ≤ d) (e : u + d < n) :
    IsZero ((derivedH (direct σ) n).obj K) :=
  Hyper.vanish (direct σ) K u n (fun i q r v => a.grauert_vanishing b m p (t i) l (by omega))

theorem hyper_bound (u : ℤ) [K.IsLE u] (t : ∀ i, Coherent R (coh K i)) {d : ℕ}
    (l : ∀ x, a.relativeDim b (σ := σ) x ≤ d) :
    ((direct σ).rightDerivedFunctorPlus.obj K).IsLE (u + d) :=
  (DerivedCategory.Plus.isLE_ι_obj_iff _ _).mp ((DerivedCategory.isLE_iff _ _).mpr
    fun n e => a.hyper_vanishing b m K p u n t l e)

theorem hyper_near {y : Y} {d : ℕ}
    (l : ∀ x, f x = y → a.relativeDim b (σ := σ) x ≤ d) :
    ∃ P : Opens Y, y ∈ P ∧ ∀ (L : DerivedCategory.Plus (SheafOfModules.{0} R)) (u n : ℤ), L.IsLE u →
      (∀ i, Coherent R (coh L i)) → u + d < n →
        ZeroOn ((derivedH (direct σ) n).obj L) P := by
  obtain ⟨P,e,l'⟩ := a.grauert_near b m p l
  refine ⟨P,e,?_⟩
  intro L u n k t h
  exact Hyper.zero_on (direct σ) L u n P (fun i q r v => l' (t i) q (by omega))

theorem hyper_compact {E : Set Y} (h : IsCompact E) :
    ∃ (P : Opens Y) (d : ℕ), E ⊆ P ∧ ∀ (L : DerivedCategory.Plus (SheafOfModules.{0} R)) (u n : ℤ), L.IsLE u →
      (∀ i, Coherent R (coh L i)) → u + d ≤ n →
        ZeroOn ((derivedH (direct σ) n).obj L) P := by
  obtain ⟨P,d,e,l⟩ := a.compact_bound b m p h
  refine ⟨P,d,e,?_⟩
  intro L u n k t w
  exact Hyper.zero_on (direct σ) L u n P (fun i q r v => l (t i) q (by omega))
end Oka.Grauert.Ringed.IsComplexSpace
