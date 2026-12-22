module

public import ANNS.ChapterIII.FiberSectionExpansion

/-! # ANNS III.2.206. The scalar cocycle and the signed coefficient equations (239) and (240) -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 220000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
namespace ANNS.ChapterIII.FiberExpansion.Overlap

set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 6200
open ANNS.ChapterII OrderedCech OrderedCech.Comparison OrderedCech.TopologicalComparison
open Set Function
open scoped Topology
attribute [local instance] OrderedCech.has_ext
open UedaEstimate UedaEstimate.Cech
variable {X : TopCat.{0}} {I J G : Type} [AddCommGroup G]
variable {U : I → Opens X} {V : J → Opens X}
variable {a b : Edges U Torus} {f g : I → X → ℂ}
open Laurent ComplexGeometry Filter
variable {A D : Opens ℂ} {W Z : Opens X} {B : Atlas X} {x : X} {w : ℂ}
variable {F G : X → ℂ → ℂ} {s t : I → X → ℂ → ℂ} {n : ℤ}
variable {F₁ F₂ : I → I → X → ℂ → ℂ} {l : I → I → X → ℂ}

def Pairwise (B : Atlas X) (U : I → Opens X) (A : Opens ℂ) (F : I → I → X → ℂ → ℂ) : Prop :=
  ∀ i j, ProductHol B (U i ⊓ U j) A (F i j)

def Family (B : Atlas X) (U : I → Opens X) (A : Opens ℂ) (s : I → X → ℂ → ℂ) : Prop :=
  ∀ i, ProductHol B (U i) A (s i)

structure Cocycle (B : Atlas X) (a : Edges U Torus) (A : Opens ℂ)
    (F : I → I → X → ℂ → ℂ) : Prop where
  hol : Pairwise B U A F
  eqn : ∀ i j k x, x ∈ U i → x ∈ U j → x ∈ U k → ∀ w ∈ A,
    F j k x ((transition a i j x)⁻¹ * w) - F i k x w + F i j x w = 0

def equation (a : Edges U Torus) (A : Opens ℂ) (F : I → I → X → ℂ → ℂ)
    (s : I → X → ℂ → ℂ) : Prop :=
  ∀ i j x, x ∈ U i → x ∈ U j → ∀ w ∈ A,
    s j x ((transition a i j x)⁻¹ * w) - s i x w = F i j x w

def coefficients (A : Opens ℂ) (F : I → I → X → ℂ → ℂ) (n : ℤ) (i j : I) (x : X) :=
  expand A (F i j x) n

def equationAt (a : Edges U Torus) (n : ℤ) (l : I → I → X → ℂ) (b : I → X → ℂ) : Prop :=
  ∀ i j x, x ∈ U i → x ∈ U j → transition a i j x ^ (-n) * b j x - b i x = l i j x

def Solves (B : Atlas X) (a : Edges U Torus) (A : Opens ℂ)
    (F : I → I → X → ℂ → ℂ) (s : I → X → ℂ → ℂ) : Prop :=
  Family B U A s ∧ equation a A F s

def SolvableAt (B : Atlas X) (a : Edges U Torus) (n : ℤ) (l : I → I → X → ℂ) : Prop :=
  ∃ f : I → X → ℂ, Hol B U f ∧ equationAt a n l f

def CoefficientsVanish (B : Atlas X) (a : Edges U Torus) (A : Opens ℂ)
    (F : I → I → X → ℂ → ℂ) : Prop :=
  ∀ n : ℤ, SolvableAt B a n (coefficients A F n)

theorem Pairwise.fiber (h : Pairwise B U A F₁) {i j : I} (hi : x ∈ U i) (hj : x ∈ U j) :
    AnalyticOnNhd ℂ (F₁ i j x) A := (h i j).fiber ⟨hi,hj⟩

theorem Pairwise.hol (h : Pairwise B U A F₁) (r : Radial A) (n : ℤ) (i j : I)
    (x : X) (hi : x ∈ U i) (hj : x ∈ U j) : B.Good (coefficients A F₁ n i j) x :=
  (h i j).coefficient r n ⟨hi,hj⟩

theorem Pairwise.restrict (h : Pairwise B U A F₁) (d : D ≤ A) : Pairwise B U D F₁ :=
  fun i j => (h i j).mono le_rfl d

theorem Cocycle.restrict (h : Cocycle B a A F₁) (d : D ≤ A) : Cocycle B a D F₁ :=
  ⟨h.hol.restrict d,fun i j k x hi hj hk w hw => h.eqn i j k x hi hj hk w (d hw)⟩

theorem Pairwise.natural (h : Pairwise B U A F₁) (r : Radial A) (p : Radial D) (d : D ≤ A)
    (n : ℤ) (i j : I) (x : X) (hi : x ∈ U i) (hj : x ∈ U j) :
    coefficients D F₁ n i j x = coefficients A F₁ n i j x :=
  congrFun (r.restrict p d (h.fiber hi hj)) n

theorem Family.terms_hol (h : Family B U A s) (r : Radial A) (n : ℤ) :
    Hol B U (terms A s n) :=
  fun i _ hi => (h i).coefficient r n hi

theorem inverse_norm (a : Edges U Torus) (i j : I) (x : X) :
    ‖(transition a i j x)⁻¹‖ = 1 := by rw [norm_inv,transition,point_norm,inv_one]

theorem inv_power (z : ℂ) (n : ℤ) : z⁻¹ ^ n = z ^ (-n) := by
  rw [inv_zpow,zpow_neg]

end ANNS.ChapterIII.FiberExpansion.Overlap
