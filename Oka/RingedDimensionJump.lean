module

public import Oka.RingedDimensionLoci

/-! The base loci of fibre support dimensions are analytic with coherent defining ideals. -/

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

def jump (M : SheafOfModules.{0} R) (q : ℕ) : Set Y :=
  {y | ∃ x, f x = y ∧ q ≤ a.fibreModuleDim b m M x}

theorem jump_eq (t : Coherent R M) (q : ℕ) :
    a.jump b m M q = LocalDimension.jump a.analytic.functions f (moduleSupport M) q := by
  rw [LocalDimension.jump,LocalDimension.stratum_eq d (a.analytic.lift b.analytic m)
    a.analytic.atlas b.analytic.atlas t]
  ext y
  exact ⟨fun ⟨x,hx,e⟩ => ⟨x,e,hx⟩,fun ⟨x,hx,e⟩ => ⟨x,e,hx⟩⟩

theorem jump_zero (t : Coherent R M) : a.jump b m M 0 = f '' moduleSupport M := by
  rw [a.jump_eq b m t,LocalDimension.jump_zero a.analytic.atlas]

theorem not_jump (t : Coherent R M) (y : Y) (n : ℕ) :
    y ∉ a.jump b m M (n+1) ↔ ∀ x, f x = y → a.fibreModuleDim b m M x ≤ n := by
  rw [a.jump_eq b m t,LocalDimension.not_jump a.analytic.atlas]
  exact LocalDimension.fibre_bound_iff d (a.analytic.lift b.analytic m)
    a.analytic.atlas b.analytic.atlas t y n

variable (h : ProperSupport f M) (s : SeparatedOnSupport f M) (t : Coherent R M)
include h s t

theorem jump_equations (q : ℕ) : b.analytic.Equations (a.jump b m M q) := by
  rw [a.jump_eq b m t]
  exact b.analytic.analytic_iff.mpr (LocalDimension.jump_analytic a.analytic.atlas
    b.analytic.atlas (a.analytic.hol b.analytic m)
    (support_analytic_thickening a.analytic.thick a.analytic.atlas t) h s q)

theorem jump_ideal (q : ℕ) : Coherent S (b.analytic.ideal (a.jump b m M q)) :=
  (b.analytic.equations_iff_coherent.mp (a.jump_equations b m h s t q)).2

theorem open_bound (n : ℕ) :
    IsOpen {y | ∀ x, f x = y → a.fibreModuleDim b m M x ≤ n} := by
  have e : {y | ∀ x, f x = y → a.fibreModuleDim b m M x ≤ n} = (a.jump b m M (n+1))ᶜ :=
    Set.ext fun z => (a.not_jump b m t z n).symm
  rw [e]
  exact (b.analytic.equations_iff_coherent.mp (a.jump_equations b m h s t _)).1.isOpen_compl
end Oka.Grauert.Ringed.IsComplexSpace
