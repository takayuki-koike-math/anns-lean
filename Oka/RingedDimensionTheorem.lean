module

public import Oka.RingedDimensionDirect

/-! Grauert's coherence theorem with bounds from the local rings and a uniform open vanishing region for all coherent sheaves. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Ringed.IsComplexSpace
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer AnalyticSheaf Stein StalkRing AnalyticDimension
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {R : TopCat.Sheaf RingCat.{0} (TopCat.of X)}
variable {S : TopCat.Sheaf RingCat.{0} (TopCat.of Y)}
variable {d : ℂ →+* Coeff R ⊤} {c : ℂ →+* Coeff S ⊤}
variable {f : TopCat.of X ⟶ TopCat.of Y} {σ : Arrow R S f}
variable (a : IsComplexSpace R d) (b : IsComplexSpace S c) (m : ComplexMap σ d c)
variable {M L : SheafOfModules.{0} R} {N : SheafOfModules.{0} S}
variable {x : X} {y : Y} {E : Set X} {F : Set Y} {q n k : ℕ}

theorem module_le (t : Coherent R M) (x : X) : a.moduleDim M x ≤ a.spaceDim x := by
  rw [a.moduleDim_eq t,a.spaceDim_eq]
  exact localDim_mono _ (Eventually.of_forall fun _ _ => trivial)

theorem fibreModule_le (t : Coherent R M) (x : X) :
    a.fibreModuleDim b m M x ≤ a.relativeDim b (σ := σ) x := by
  rw [a.fibreModuleDim_eq b m t,a.relativeDim_eq b m]
  exact localDim_mono _ (Eventually.of_forall fun _ v => v.2)

variable [T2Space X] (p : IsProperMap f)
include a b m p

theorem grauert_dimension (t : Coherent R M) (q : ℕ) :
    Coherent S (((direct σ).rightDerived q).obj M) ∧
    moduleSupport (((direct σ).rightDerived q).obj M) ⊆ a.jump b m M q ∧
    ∀ y : Y, b.moduleDim (((direct σ).rightDerived q).obj M) y + q ≤
      ⨆ x : {z | f z = y ∧ q ≤ a.fibreModuleDim b m M z}, a.moduleDim M x.val := by
  have s : SeparatedOnSupport f M := fun _ _ _ _ _ e => disjoint_nhds_nhds.mpr e
  have h := properSupport_of_proper p M
  exact ⟨a.grauert b m p t q,a.support_jump b m h s t q,a.stalk_sup b m h s t q⟩

theorem grauert_bound (t : Coherent R M) (q : ℕ)
    (v : ∀ x, a.spaceDim x ≤ ((n+q : ℕ) : WithBot ℕ∞)) :
    ∀ y, b.moduleDim (((direct σ).rightDerived q).obj M) y ≤ n :=
  a.dimension_bound b m (properSupport_of_proper p M)
    (fun _ _ _ _ _ e => disjoint_nhds_nhds.mpr e) t q (fun x => (a.module_le t x).trans (v x))

theorem grauert_vanishing (t : Coherent R M)
    (l : ∀ x, a.relativeDim b (σ := σ) x ≤ n) (k : n < q) :
    IsZero (((direct σ).rightDerived q).obj M) :=
  a.vanish b m (properSupport_of_proper p M)
    (fun _ _ _ _ _ e => disjoint_nhds_nhds.mpr e) t
    (fun x => (a.fibreModule_le b m t x).trans (l x)) k

theorem grauert_near (l : ∀ x, f x = y → a.relativeDim b (σ := σ) x ≤ n) :
    ∃ P : Opens Y, y ∈ P ∧ ∀ {L : SheafOfModules.{0} R}, Coherent R L →
      ∀ q > n, ZeroOn (((direct σ).rightDerived q).obj L) P := by
  have e : Bounded a.analytic.functions (univ ∩ Fiber f y) n := by
    rw [univ_inter]
    rintro x (rfl : f x = y)
    rw [← a.relativeDim_eq b m]
    exact l _ rfl
  obtain ⟨P,r,h⟩ := LocalDimension.uniform (a.analytic.lift b.analytic m)
    a.analytic.atlas b.analytic.atlas (analytic_univ _) (p.restrict isClosed_univ)
    (fun _ _ _ _ _ k => disjoint_nhds_nhds.mpr k) e
  exact ⟨P,r,fun {L} t => h (subset_univ _) t⟩
end Oka.Grauert.Ringed.IsComplexSpace
