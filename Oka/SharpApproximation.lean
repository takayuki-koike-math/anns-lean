module

public import Oka.SharpDetection
public import Oka.SharpDivision

/-! The precise obstruction to approximating a section by elements of the algebraic radical along a closed discrete family of jets. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Nullstellensatz
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf Cartan StalkRing Stein.Thickening
variable {Y : Type} [TopologicalSpace Y] {B : Functions Y}
variable {S : TopCat.Sheaf RingCat.{0} (TopCat.of Y)}
variable {U V W : Opens Y} {p : Y} {J : Type} [Fintype J]
variable (D : Thickening S B) (b : Atlas B)
variable (f : J → Coeff S ⊤)
variable (c : ℂ →+* Coeff S ⊤)
variable {E : Set Y} (d : Remmert.Isolated E)
variable [T2Space Y] [LocallyCompactSpace Y] [SigmaCompactSpace Y]
variable (H : IsStein B) (hs : Coherent S (SheafOfModules.unit S))

def Approximable (E : Set Y) (g : Coeff S ⊤) : Prop :=
  let _ := Adic.ring D
  ∀ n : E → ℕ, ∃ z ∈ (ideal f).radical, ∀ y : E,
    global S y.val z - global S y.val g ∈ maximal D y.val ^ n y

include b c d H hs

theorem approximation_iff (g : Coeff S ⊤) :
    Approximable D f E g ↔ ∃ k : ℕ, ∀ y : E, global S y.val g ^ k ∈ idealAt f y.val := by
  let _ := Adic.ring D
  constructor
  · intro h
    choose n hn using fun y : E =>
      detect_local D b y.val (idealAt f y.val) (global S y.val g)
    obtain ⟨z,hz,e⟩ := h n
    obtain ⟨k,hk⟩ := Ideal.mem_radical_iff.mp hz
    refine ⟨k,fun y => hn y _ (e y) _ ?_⟩
    rw [← map_pow]
    exact localize f _ hk _
  rintro ⟨k,hk⟩
  have h (y : E) : global S y.val g ^ (k+1) ∈ idealAt f y.val := by
    rw [pow_succ']
    exact Ideal.mul_mem_left _ _ (hk y)
  intro n
  obtain ⟨z,hz,e⟩ := divide_power D b c d n H hs f g (Nat.succ_pos k) h
  exact ⟨z,Ideal.mem_radical_iff.mpr ⟨_,hz⟩,e⟩

theorem approximation_all :
    (∀ g ∈ vanishingIdeal D f, Approximable D f E g) ↔
      ∃ k : ℕ, ∀ y : E, index D b f y.val ≤ k := by
  constructor
  · intro h
    obtain ⟨g,hg,k⟩ := attain D b f c H hs d
    obtain ⟨n,hn⟩ := (approximation_iff D b f c d H hs g).mp (h g hg)
    exact ⟨n,fun y => (k y n).mp (hn y)⟩
  rintro ⟨n,hn⟩ g hg
  apply (approximation_iff D b f c d H hs g).mpr
  exact ⟨n,fun y => (test_power D b f y.val n).mp (hn y) _
    (germ_zero_le D b f y.val (Ideal.mem_map_of_mem _ hg))⟩

omit d in
theorem approximate_finite (h : E.Finite) (g : Coeff S ⊤) (hg : g ∈ vanishingIdeal D f) :
    Approximable D f E g := by
  obtain ⟨k,hk⟩ := compact_index D b f h.isCompact
  exact (approximation_all D b f c (E := E) (finite_isolated h) H hs).mpr
    ⟨k,fun y => hk y.val y.property⟩ g hg
end Oka.Grauert.Nullstellensatz
