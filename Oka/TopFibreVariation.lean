module

public import Oka.TopFibreSpecialization

/-! Variation of actual top cohomology on reduced bases and comparison on the finite-support locus. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.TopFibre
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer AnalyticSheaf Stein
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {A : Functions X} {B : Functions Y}
variable {f : TopCat.of X ⟶ TopCat.of Y} {V W : Opens Y}
variable {R : TopCat.Sheaf RingCat.{0} (TopCat.of X)}
variable {T : Thickening R A} {g : Map A B f}
variable (u : Layers.Lift T (unthick B) g)
variable {M N : SheafOfModules.{0} R}
open Cartan Parameter Stein.Open ComplexStalk StalkRing StalkModule Adic
variable (M) (q : ℕ) (p : Y)
open Locality

variable (a : Atlas A) (b : Atlas B)
variable [T2Space X] [LocallyCompactSpace X] [SecondCountableTopology X]
variable [T2Space Y] [LocallyCompactSpace Y] [SecondCountableTopology Y]
variable (hf : ProperSupport f M) (hM : Coherent R M)
open CohomologicalDimension LocalRank



include a b hf hM

theorem constant (hd : ∀ᶠ y in 𝓝 p, relative M y a hf ≤ q) (r : ℕ) :
    (∀ᶠ y in 𝓝 p, first u M q b.scalars b y = r) ↔ FreeNear (Parameter.image u M q) p r :=
  constant_iff u M q b.scalars p a b hf hM rfl (fun _ => Function.injective_id) hd r

theorem finite_near (he : (moduleSupport M ∩ Fiber f p).Finite) (r : ℕ) :
    (∀ᶠ y in 𝓝 p, first u M 0 b.scalars b y = r) ↔ FreeNear (Parameter.image u M 0) p r := by
  apply constant u M 0 p a b hf hM _ r
  have ho := SupportedFibres.finite_isOpen (T := T) M a b hf hM g
  exact mem_of_superset (ho.mem_nhds he) fun y hy =>
    ((relative_zero M y a b hf g T hM).mpr hy).le

theorem jet_iff (hd : ∀ᶠ y in 𝓝 p, relative M y a hf ≤ q) :
    (∀ᶠ y in 𝓝 p, first u M q b.scalars b y = first u M q b.scalars b p) ↔
      ∀ k : ℕ, ∃ n ≥ k, number u M q b.scalars b n p =
        first u M q b.scalars b p * ringLength (unthick B) b.scalars p n :=
  (constant u M q p a b hf hM hd _).trans
    (cofinal u M q b.scalars p a b hf hM rfl hd.self_of_nhds)

theorem generic_growth :
    ∃ Z : Set Y, AnalyticSubset B Z ∧ Dense Zᶜ ∧
      ∀ y ∉ Z, ∃ (V : Opens Y) (_ : y ∈ V) (r : ℕ → ℕ) (m : ℕ),
        (∀ i ≥ m, r i = 0) ∧ ∀ z ∈ V, ∀ i ≥ relative M z a hf,
          first u M i b.scalars b z = r i ∧ ∀ n, number u M i b.scalars b n z =
            r i * ringLength (unthick B) b.scalars z n := by
  refine ⟨ImageRank.singular u M,ImageRank.reduced_analytic u M a b hf hM,
    (ImageRank.dense_open u M a b hf hM).2,?_⟩
  intro y hy
  obtain ⟨V,hv,r,m,hr,he⟩ := ImageRank.simultaneous u M y a b hf hM hy
  refine ⟨V,hv,r,m,hr,?_⟩
  intro z hz i hi
  exact ⟨(first_eq u M i b.scalars z a b hf hM hi).trans
    (size_of_near _ _ _ _ b rfl (he z hz i)),
    equality u M i b.scalars z a b hf hM rfl hi _ (he z hz i)⟩

end Oka.Grauert.TopFibre
