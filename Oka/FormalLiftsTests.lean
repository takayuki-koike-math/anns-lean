module

public import Oka.FormalLiftsPointTest

/-! Subspaces of cohomology classes whose restrictions lift at a prescribed finite set of points and a fixed order. Each such subspace has finite codimension. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.FormalLifts
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf Cartan Stein.Open ComplexStalk StalkRing StalkModule Adic Locality LocalAdic Serre
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {A : Functions X} {B : Functions Y}
variable {R : TopCat.Sheaf RingCat.{0} (TopCat.of X)}
variable {S : TopCat.Sheaf RingCat.{0} (TopCat.of Y)}
variable {f : TopCat.of X ⟶ TopCat.of Y}
variable {T : Thickening R A} {D : Thickening S B} {g : Map A B f}
variable (u : Layers.Lift T D g) {M N : SheafOfModules.{0} R}
variable (w : M ⟶ N) (q : ℕ) (c : ℂ →+* Coeff S ⊤) (p : Y)
variable [T2Space X] [LocallyCompactSpace X] [SecondCountableTopology X]
variable [T2Space Y] [LocallyCompactSpace Y] [SecondCountableTopology Y]
variable (a : Atlas A) (b : Atlas B) (H : IsStein B)
variable (hf : ProperSupport f M) (hM : Coherent R M)
variable (hk : ProperSupport f N) (hN : Coherent R N)
variable (hc : (D.map ⊤).comp c = b.scalars)

def globalKernel (i : Finset Y × ℕ) :
    let _ := complexModule ((pull u.σ ⊤).comp c) N q
    Submodule ℂ ((under N).H q) :=
  let _ := complexModule ((pull u.σ ⊤).comp c) N q
  ⨅ y : i.1, (pointKernel u w q c y.val a b i.2).comap (Exceptional.sectionGerm u q c N y.val)

def globalCount (F : Finset Y) (n : ℕ) :=
  let _ := complexModule ((pull u.σ ⊤).comp c) N q
  Tests.count (globalKernel u w q c a b (F,n))

section
omit [LocallyCompactSpace X] [SecondCountableTopology X]
  [LocallyCompactSpace Y] [SecondCountableTopology Y]

theorem global_mem (i : Finset Y × ℕ) (v : (under N).H q) :
    let _ := complexModule ((pull u.σ ⊤).comp c) N q
    v ∈ globalKernel u w q c a b i ↔ ∀ y : i.1, LiftsAt u w q c y.val a b v i.2 := by
  let _ := complexModule ((pull u.σ ⊤).comp c) N q
  dsimp only
  rw [globalKernel,Submodule.mem_iInf]
  rfl

theorem global_decreasing :
    let _ := complexModule ((pull u.σ ⊤).comp c) N q
    Antitone (globalKernel u w q c a b) := by
  let _ := complexModule ((pull u.σ ⊤).comp c) N q
  dsimp only
  intro i j hij v hv
  apply (global_mem u w q c a b i v).mpr
  intro y
  exact point_decreasing u w q c y.val a b hij.2
    (show Exceptional.sectionGerm u q c N y.val v ∈ pointKernel u w q c y.val a b j.2 from
      (global_mem u w q c a b j v).mp hv ⟨y.val,hij.1 y.property⟩)
end

include a b hk hN hc

omit [SecondCountableTopology Y] in
theorem global_finite (i : Finset Y × ℕ) :
    let _ := complexModule ((pull u.σ ⊤).comp c) N q
    FiniteDimensional ℂ ((under N).H q ⧸ globalKernel u w q c a b i) := by
  let _ := complexModule ((pull u.σ ⊤).comp c) N q
  have fin (y : (i.1 : Set Y)) : FiniteDimensional ℂ (Exceptional.level u q c b N y.val i.2) :=
    LocalAdic.finite_level u N q c y.val _ a b hk hN (coordinates_closed D b y.val) hc i.2
  have := (i.1.finite_toSet).to_subtype
  let F := Exceptional.stages u q c a b N (i.1 : Set Y) i.2
  dsimp only
  apply (Adic.finite_quotient F (globalKernel u w q c a b i) ?_).1
  intro v hv
  apply (global_mem u w q c a b i v).mpr
  intro y
  have e : restrict u q c y.val a b N i.2 v = 0 :=
    congrFun (LinearMap.mem_ker.mp hv) y
  exact ⟨0,(map_zero _).trans e.symm⟩

include H hf hM
omit hc in
theorem all_tests (v : (under N).H q) :
    let _ := complexModule ((pull u.σ ⊤).comp c) N q
    let _ := complexModule ((pull u.σ ⊤).comp c) M q
    v ∈ (linearMap ((pull u.σ ⊤).comp c) q w).range ↔ ∀ i, v ∈ globalKernel u w q c a b i := by
  let _ := complexModule ((pull u.σ ⊤).comp c) N q
  let _ := complexModule ((pull u.σ ⊤).comp c) M q
  apply (global_iff u w q c a b H hf hM hk hN v).trans
  exact ⟨fun h i => (global_mem u w q c a b i v).mpr (fun y => h y.val i.2),
    fun e y n => (global_mem u w q c a b ({y},n) v).mp (e _) ⟨y,Finset.mem_singleton_self y⟩⟩
end Oka.Grauert.FormalLifts
