module

public import Oka.DerivedSectionsComparison
public import Oka.SteinCartan
public import Oka.SteinDomains

/-! Cartan B stated for the actual right-derived functor of module-valued evaluation. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.DerivedSections
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Stein Transfer AnalyticSheaf Cartan Resolution HomologicalComplex InjectiveResolution
variable {X : Type} [TopologicalSpace X] {R : TopCat.Sheaf RingCat.{0} (TopCat.of X)}
variable {M N : SheafOfModules.{0} R} (U : Opens X)
variable (a : M ⟶ N) (I : InjectiveResolution M) (J : InjectiveResolution N) (q : ℕ)

theorem zero_iff (M : SheafOfModules.{0} R) (q : ℕ) :
    IsZero ((derived R ⊤ q).obj M) ↔ Subsingleton ((under M).H q) := by
  rw [← vanish_iff]
  constructor
  · intro hz
    have h := hz.eq_of_src (𝟙 ((derived R ⊤ q).obj M)) 0
    have vanish (x : (derived R ⊤ q).obj M) : x = 0 :=
      ConcreteCategory.congr_hom h x
    exact ⟨fun x y => (vanish x).trans (vanish y).symm⟩
  · intro h
    rw [IsZero.iff_id_eq_zero]
    ext x
    exact h.elim _ _

theorem stein [T2Space X] [LocallyCompactSpace X] [SigmaCompactSpace X]
    {A : Functions X} (T : Thickening R A) (H : IsStein A) (h : Coherent R M)
    {q : ℕ} (hq : 0 < q) :
    IsZero ((derived R ⊤ q).obj M) :=
  (zero_iff M q).mpr ((T.cartan H h).2 q hq)

theorem domain {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]
    [FiniteDimensional ℂ V] {D : Opens V}
    {F : SheafOfModules.{0} (structureSheaf (E := V) D)}
    (hc : HolomorphicallyConvex V D) (h : Coherent (structureSheaf (E := V) D) F)
    {q : ℕ} (hq : 0 < q) :
    IsZero ((derived (structureSheaf (E := V) D) ⊤ q).obj F) :=
  (zero_iff F q).mpr (domain_theoremB hc h hq)
end Oka.Grauert.DerivedSections
