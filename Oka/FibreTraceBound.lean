module

public import Oka.FibreTraceAlgebra

/-! Uniform bounds for the dimensions of the algebras of functions induced on fibres. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.FibrePairs
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer AnalyticSheaf Stein Cartan Remmert Fibres
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {A : Functions X} {B : Functions Y}
variable {f : TopCat.of X ⟶ TopCat.of Y} {g : Map A B f}
variable {Z E : Set X} {p : Y} {x y : X} {U W : Opens X} {V D : Opens Y}
variable {I : Type} [Fintype I]


theorem trace_span (g : Map A B f) (ht : (push g.ringMap (QuotientSheaf A Z)).IsFiniteType)
    (p : Y) : ∃ (V : Opens Y) (_ : p ∈ V) (I : Type) (_ : Fintype I)
      (s : I → Sec (QuotientSheaf A Z) (pre f V)),
      ∀ (q : Y) (hq : q ∈ V) (u : points Z f q → ℂ), Occurs A u →
        ∃ a : I → ℂ, ∀ x, ∑ i, a i * trace hq (s i) x = u x := by
  obtain ⟨V,hv,I,fi,s,hs⟩ := SupportedFibres.generators_near g ht p
  refine ⟨V,hv,I,fi,s,?_⟩
  rintro q hq _ ⟨W,hw,t,rfl⟩
  let l : V ⊓ W ≤ V := inf_le_left
  let r : V ⊓ W ≤ W := inf_le_right
  obtain ⟨D,k,hd,a,ha⟩ := hs q _ l (rst _ (pre_le f r) t) ⟨hq,hw⟩
  refine ⟨fun i => B.ev ⟨q,hd⟩ (a i),fun x => ?_⟩
  rw [rst_rst] at ha
  have e := congrArg (Remmert.eval (atPoint hd x) x.property.1) ha
  rw [map_sum] at e
  refine Eq.trans ?_ (e.trans (value_res _ _ _ _))
  apply Finset.sum_congr rfl
  intro i _
  change _ = value (atPoint hd x) x.property.1 _
  rw [value_smul,g.ev,value_res]
  exact congrArg (fun z : D => B.ev z (a i) * trace hq (s i) x)
    (Subtype.ext (show f x.val = q from x.property.2).symm)

theorem bounded (a : Atlas A) (g : Map A B f)
    (ht : (push g.ringMap (QuotientSheaf A Z)).IsFiniteType) (p : Y) :
    ∃ (V : Opens Y) (_ : p ∈ V) (m : ℕ), ∀ q ∈ V,
      FiniteDimensional ℂ (algebra a f Z q) ∧ Module.finrank ℂ (algebra a f Z q) ≤ m := by
  obtain ⟨V,hv,I,fi,s,hs⟩ := trace_span g ht p
  refine ⟨V,hv,Fintype.card I,fun q hq => ?_⟩
  let L := combinations (fun i => trace hq (s i))
  have i : (algebra a f Z q).toSubmodule ≤ LinearMap.range L := by
    intro u hu
    obtain ⟨c,hc⟩ := hs q hq u hu
    exact ⟨c,funext hc⟩
  have H := Submodule.finiteDimensional_of_le i
  refine ⟨H,?_⟩
  have hle := (Submodule.finrank_mono i).trans (LinearMap.finrank_range_le L)
  rw [Module.finrank_fintype_fun_eq_card] at hle
  exact hle
end Oka.Grauert.FibrePairs
