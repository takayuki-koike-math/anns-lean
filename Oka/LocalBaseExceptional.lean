module

public import Oka.LocalBaseOrders
public import Oka.JointGenericFreeness
public import Oka.JointTrivialization

/-! The union of the nonfree loci strictly above a prescribed degree is analytic. The union is locally finite by Grauert vanishing. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.LocalBase
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf Cartan Parameter ComplexStalk Adic StalkRing StalkModule RingTheory.Sequence Stein.Open Locality LocalAdic RegularSequence
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {A : Functions X} {B : Functions Y}
variable {R : TopCat.Sheaf RingCat.{0} (TopCat.of X)}
variable {S : TopCat.Sheaf RingCat.{0} (TopCat.of Y)}
variable {f : TopCat.of X ⟶ TopCat.of Y}
variable {T : Thickening R A} {D : Thickening S B} {g : Map A B f}
variable (u : Layers.Lift T D g) {M N : SheafOfModules.{0} R}
variable (M) (q : ℕ) (c : ℂ →+* Coeff S ⊤) (p : Y)
variable {V W : Opens Y} (U : Opens Y)

def exceptional : Set Y :=
  {y | ∃ i, q < i ∧ ¬ ∃ n, LocalRank.FreeNear (Parameter.image u M i) y n}

theorem outside :
    p ∉ exceptional u M q ↔ ∀ i, q < i → ∃ n, LocalRank.FreeNear (Parameter.image u M i) p n :=
  ⟨fun h i hi => not_not.mp fun hn => h ⟨i,hi,hn⟩,fun h ⟨i,hi,e⟩ => e (h i hi)⟩

theorem exceptional_le : exceptional u M q ⊆ ImageRank.singular u M := by
  rintro y ⟨i,_,hi⟩
  exact ⟨i,hi⟩

theorem decreasing {i : ℕ} (h : i ≤ q) : exceptional u M q ⊆ exceptional u M i := by
  rintro y ⟨j,hj,e⟩
  exact ⟨j,h.trans_lt hj,e⟩

variable [T2Space X] [LocallyCompactSpace X] [SecondCountableTopology X]
variable [T2Space Y] [LocallyCompactSpace Y] [SecondCountableTopology Y]
variable (a : Atlas A) (b : Atlas B) (hf : ProperSupport f M) (hM : Coherent R M)
include a b hf hM

theorem analytic (hc : (D.map ⊤).comp c = b.scalars)
    (hS : Coherent S (SheafOfModules.unit S)) : AnalyticSubset B (exceptional u M q) := by
  apply analytic_iff_equations.mpr
  intro y
  obtain ⟨V,m,hy,e⟩ := ImageRank.finite_window u M y a b hf hM
  have he : EquationsAt B
      (⋃ j : Fin m, {z | ¬ ∃ n, LocalRank.FreeNear (Parameter.image u M (q+1+j.val)) z n}) y :=
    EquationsAt.finite_union fun j => analytic_iff_equations.mp
      (LocalRank.nonfree D c _ b hc hS (grauert_on_support u a b hf hM _)) y
  apply he.congr
  filter_upwards [V.isOpen.mem_nhds hy] with x hx
  simp only [mem_iUnion,mem_ofPred_eq,exceptional]
  constructor
  · rintro ⟨j,hj⟩
    exact ⟨_,by show q < q+1+j.val; omega,hj⟩
  · rintro ⟨i,hi,h⟩
    have hm : i < m := lt_of_not_ge fun k => h ⟨0,e x hx i k⟩
    refine ⟨⟨i-(q+1),by omega⟩,?_⟩
    dsimp only
    rwa [Nat.add_sub_of_le hi]
end Oka.Grauert.LocalBase
