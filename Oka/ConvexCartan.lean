module

public import Oka.ConvexInterpolation

/-! Converses to Cartan theorem B. Vanishing in degree one on the ideals of closed discrete sets suffices. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Convexity
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf Cartan
variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
variable {A : Functions X} {B : Functions Y} {C : Functions Z}
variable {U V W : Opens X} {K L : Set X} {x : X} {I : Type} [Fintype I]

abbrev Vanishes {R : TopCat.Sheaf RingCat.{0} (TopCat.of X)}
    (M : SheafOfModules.{0} R) (q : ℕ) :=
  Subsingleton (((SheafOfModules.toSheaf _).obj M).H q)

theorem extend_of_H1 (h : AnalyticSubset A K) (hv : Vanishes (A.vanishingIdeal K) 1)
    {f : K → ℂ} (hf : Stein.Regular A K f) :
    ∃ t : A.Global, ∀ x : K, A.val t x = f x := by
  have hall (x : X) : ∃ U : Opens X, x ∈ U ∧ ∃ b : Coeff A.R U,
      ∀ y : U, ∀ hy : y.val ∈ K, A.ev y b = f ⟨y.val,hy⟩ := by
    by_cases hx : x ∈ K
    · exact hf ⟨x,hx⟩
    · exact ⟨⟨Kᶜ,h.closed.isOpen_compl⟩,hx,0,fun y hy => (y.property hy).elim⟩
  choose V hV a ha using hall
  have he (i j : X) (W : Opens X) (k : W ≤ V i) (l : W ≤ V j) :
      rst A.unit k (a i) - rst A.unit l (a j) ∈ (A.ideal K).obj (op W) := by
    change A.vanishes K (ρ A.R k (a i) - ρ A.R l (a j))
    intro y hy
    rw [map_sub,A.res,A.res,ha i _ hy,ha j _ hy,sub_self]
  obtain ⟨b,hb⟩ := patch_of_vanish (A.ideal K) hv
    V (fun x => ⟨x,hV x⟩) a he
  refine ⟨b,fun x => ?_⟩
  have hz : A.vanishes K (ρ A.R (le_top (a := V x.val)) b - a x.val) := hb x
  have e := hz ⟨x,hV x⟩ x.property
  rw [map_sub,A.res,ha _ _ x.property,sub_eq_zero] at e
  exact e

variable [T2Space X] [LocallyCompactSpace X] [SecondCountableTopology X] (a : Atlas A)
include a

theorem discrete_ideals_iff :
    IsStein A ↔ ∀ D : Set X, IsClosed D → _root_.IsDiscrete D →
      Vanishes (A.vanishingIdeal D) 1 := by
  constructor
  · intro h D hd d
    exact h.theoremB (a.ideal_coherent (a.analytic_discrete hd (isolated d))) Nat.one_pos
  · intro h
    apply (interpolation_iff a).mpr
    intro D hd d f
    exact extend_of_H1 (a.analytic_discrete hd (isolated d)) (h D hd d) (regular a d f)

theorem first_iff :
    IsStein A ↔ ∀ M : SheafOfModules.{0} A.R, Coherent A.R M → Vanishes M 1 := by
  refine ⟨fun h _ hM => h.theoremB hM Nat.one_pos,fun h => (discrete_ideals_iff a).mpr ?_⟩
  intro D hd d
  exact h _ (a.ideal_coherent (a.analytic_discrete hd (isolated d)))

theorem cartan_iff :
    IsStein A ↔ ∀ M : SheafOfModules.{0} A.R, Coherent A.R M →
      ∀ q : ℕ, 0 < q → Vanishes M q :=
  ⟨fun h _ hM _ hq => h.theoremB hM hq,
    fun h => (first_iff a).mpr (fun _ hM => h _ hM 1 Nat.one_pos)⟩
end Oka.Grauert.Convexity
