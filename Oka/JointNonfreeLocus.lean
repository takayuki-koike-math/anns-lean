module

public import Oka.DenseFrames
public import Oka.PointBaseChange

/-! One analytic exceptional set for local freeness of all higher direct images at once. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.ImageRank
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer AnalyticSheaf Stein
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {A : Functions X} {B : Functions Y}
variable {f : TopCat.of X ⟶ TopCat.of Y} {V W : Opens Y}
variable {R : TopCat.Sheaf RingCat.{0} (TopCat.of X)}
variable {S : TopCat.Sheaf RingCat.{0} (TopCat.of Y)}
variable {T : Thickening R A} {D : Thickening S B} {g : Map A B f}
variable (u : Layers.Lift T D g)
variable {M N : SheafOfModules.{0} R} {L : SheafOfModules.{0} S}
open Cartan Parameter Stein.Open ComplexStalk StalkRing StalkModule Adic
variable (M) (q : ℕ) (c : ℂ →+* Coeff S ⊤) (p : Y)
open Locality

variable (a : Atlas A) (b : Atlas B)
variable [T2Space X] [LocallyCompactSpace X] [SecondCountableTopology X]
variable [T2Space Y] [LocallyCompactSpace Y] [SecondCountableTopology Y]
variable (hf : ProperSupport f M) (hM : Coherent R M)
open CohomologicalDimension LocalRank
variable (hc : (D.map ⊤).comp c = b.scalars)


def singular : Set Y := {y | ∃ q : ℕ, ¬ ∃ r : ℕ, FreeNear (Parameter.image u M q) y r}

omit [T2Space X] [LocallyCompactSpace X] [SecondCountableTopology X]
  [T2Space Y] [LocallyCompactSpace Y] [SecondCountableTopology Y] in
theorem outside : p ∉ singular u M ↔ ∀ q, ∃ r, FreeNear (Parameter.image u M q) p r :=
  ⟨fun h q => not_not.mp fun hn => h ⟨q,hn⟩,fun h ⟨q,hn⟩ => hn (h q)⟩

include a b hf hM

omit [LocallyCompactSpace Y] [SecondCountableTopology Y] in
theorem finite_window :
    ∃ (V : Opens Y) (m : ℕ), p ∈ V ∧
      ∀ y ∈ V, ∀ q ≥ m, FreeNear (Parameter.image u M q) y 0 := by
  obtain ⟨V,m,hp,hv⟩ := grauert_support_vanishing u a b hf p
  exact ⟨V,m,hp,fun y hy q hq => free_zero _ _ fun h =>
    h ⟨V,hy,hv (L := M) subset_rfl hM _ hq⟩⟩

include hc in
theorem singular_analytic (hS : Coherent S (SheafOfModules.unit S)) :
    AnalyticSubset B (singular u M) := by
  apply analytic_iff_equations.mpr
  intro y
  obtain ⟨V,m,hy,e⟩ := finite_window u M y a b hf hM
  have he : EquationsAt B
      (⋃ i : Fin m, {z | ¬ ∃ r, FreeNear (Parameter.image u M i) z r}) y :=
    EquationsAt.finite_union fun i => analytic_iff_equations.mp
      (nonfree D c _ b hc hS (grauert_on_support u a b hf hM i)) y
  apply he.congr
  filter_upwards [V.isOpen.mem_nhds hy] with x hx
  simp only [mem_iUnion,mem_ofPred_eq,singular]
  constructor
  · rintro ⟨i,hi⟩
    exact ⟨i,hi⟩
  · rintro ⟨i,hi⟩
    exact ⟨⟨i,lt_of_not_ge fun h => hi ⟨0,e x hx i h⟩⟩,hi⟩

omit [LocallyCompactSpace Y] [SecondCountableTopology Y] in
theorem simultaneous (h : p ∉ singular u M) :
    ∃ (V : Opens Y) (_ : p ∈ V) (r : ℕ → ℕ) (m : ℕ),
      (∀ q ≥ m, r q = 0) ∧ ∀ y ∈ V, ∀ q, FreeNear (Parameter.image u M q) y (r q) := by
  obtain ⟨V,m,hp,e⟩ := finite_window u M p a b hf hM
  choose k hk using (outside u M p).mp h
  have he (q : Fin m) : ∀ᶠ x in 𝓝 p, FreeNear (Parameter.image u M q) x (k q) :=
    FreeNear.eventually _ _ (hk q)
  obtain ⟨P,hh,ho,hp'⟩ := mem_nhds_iff.mp (eventually_all.mpr he)
  let r := fun q => if q < m then k q else 0
  refine ⟨V ⊓ ⟨P,ho⟩,⟨hp,hp'⟩,r,m,fun q hq => ite_eq_right (not_lt.mpr hq),?_⟩
  intro x hx q
  unfold r
  split
  · next hq => exact hh hx.2 ⟨q,hq⟩
  · next hq => exact e x hx.1 _ (le_of_not_gt hq)

end Oka.Grauert.ImageRank
