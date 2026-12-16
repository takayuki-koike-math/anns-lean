module

public import Oka.ResidueMatrix
public import Oka.LocalAnalyticSets
public import Mathlib.Topology.Semicontinuity.Defs

/-! Analytic rank-jump loci and upper semicontinuity, including singular and nonreduced analytic bases. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.LocalRank
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Stein Transfer AnalyticSheaf ComplexStalk StalkRing
variable {Y : Type} [TopologicalSpace Y] {B : Functions Y}
variable {S : TopCat.Sheaf RingCat.{0} (TopCat.of Y)}
variable {U V W : Opens Y}
variable (D : Thickening S B)
variable {c : ℂ →+* Coeff S ⊤} {M N : SheafOfModules.{0} S} {p : Y}
open StalkModule Stein.Thickening
variable (c) (M) (p)
variable {I J : Type} [Fintype I] [Fintype J]
variable (b : Atlas B) (hc : (D.map ⊤).comp c = b.scalars)


theorem analytic_rank_lt (H : Matrix I J (Coeff B.R U)) (hp : p ∈ U)
    (n : ℕ) {Z : Set Y} (hz : ∀ x : U, x.val ∈ Z ↔ (H.map (B.ev x)).rank < n) :
    EquationsAt B Z p := by
  let _ : CommRing (Coeff B.R U) :=
    { (inferInstance : Ring (Coeff B.R U)) with
      mul_comm := fun x y => B.ext fun r => by rw [map_mul,map_mul,mul_comm] }
  refine ⟨U,hp,(Fin n → I) × (Fin n → J),inferInstance,
    fun i => (H.submatrix i.1 i.2).det,?_⟩
  intro x
  rw [hz,← not_le,rank_by_minors]
  constructor
  · intro h i
    rw [RingHom.map_det]
    exact by_contra fun he => h ⟨i.1,i.2,he⟩
  · rintro h ⟨i,j,hij⟩
    have e := h (i,j)
    rw [RingHom.map_det] at e
    exact hij e

variable (hM : Coherent S M)
include hc hM

theorem analytic (k : ℕ) : AnalyticSubset B {p | k ≤ size D c M p} := by
  apply analytic_iff_equations.mpr
  intro p
  obtain ⟨U,hu,I,fI,s,hs⟩ := generating hM.1 p
  obtain ⟨V,i,hv,J,fJ,t,ht⟩ := relators hM s hu
  refine analytic_rank_lt p (relations D t) hv (Fintype.card I + 1 - k) ?_
  intro x
  change k ≤ size D c M x.val ↔ (evaluated D t x).rank < Fintype.card I + 1 - k
  have he : size D c M x.val + (evaluated D t x).rank = Fintype.card I :=
    formula D c b hc hs ht x.property
  omega

theorem semicontinuity : UpperSemicontinuous (size D c M) := by
  refine upperSemicontinuous_iff_isOpen_preimage.mpr fun n => ?_
  simpa only [Set.compl_ofPred,Set.preimage,Set.mem_Iio,not_le] using
    (analytic D c M b hc hM n).closed.isOpen_compl

theorem upper (p : Y) : ∀ᶠ y in 𝓝 p, size D c M y ≤ size D c M p := by
  have h := (semicontinuity D c M b hc hM).isOpen_preimage (size D c M p + 1)
  exact mem_of_superset (h.mem_nhds (show p ∈ _ from Nat.lt_succ_self _)) fun _ he =>
    Nat.le_of_lt_succ he

end Oka.Grauert.LocalRank
