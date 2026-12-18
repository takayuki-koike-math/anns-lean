module

public import Oka.ArtinSquareTensor

/-! Artinian test quotients of a finite algebra and joint separation by these quotients. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.ArtinSquare
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open IsLocalRing TensorProduct
variable {R S A B E C : Type} [CommRing R] [CommRing S] [CommRing A] [CommRing B]
variable [CommRing E] [CommRing C]
open scoped TensorProduct

variable [IsLocalRing A] [Algebra A C]

def level (A C : Type) [CommRing A] [CommRing C] [IsLocalRing A] [Algebra A C]
    (j : ℕ) : Ideal C :=
  Ideal.map (algebraMap A C) (maximalIdeal A ^ j)

theorem level_zero (j : ℕ) (a : A) (ha : a ∈ maximalIdeal A ^ j) :
    Ideal.Quotient.mk (level A C j) (algebraMap A C a) = 0 :=
  Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_map_of_mem _ ha)

theorem level_artinian [IsNoetherianRing A] [Module.Finite A C] (j : ℕ) :
    IsArtinianRing (C ⧸ level A C j) := by
  apply isArtinian_of_tower A
  apply Flatness.artinian j
  refine eq_bot_iff.mpr (Submodule.smul_le.mpr ?_)
  intro a ha y _
  rw [Submodule.mem_bot]
  rw [Algebra.smul_def,IsScalarTower.algebraMap_apply A C _,Ideal.Quotient.algebraMap_eq,
    level_zero j a ha,zero_mul]

theorem level_separated [IsNoetherianRing A] [Module.Finite A C] (z : C)
    (h : ∀ j, Ideal.Quotient.mk (level A C j) z = 0) : z = 0 := by
  change z ∈ (⊥ : Submodule A C)
  rw [← Ideal.iInf_pow_smul_eq_bot_of_isLocalRing (maximalIdeal A)
    (maximalIdeal.isMaximal A).ne_top, Submodule.mem_iInf]
  intro j
  rw [Ideal.smul_top_eq_map]
  exact Ideal.Quotient.eq_zero_iff_mem.mp (h j)
end Oka.Grauert.ArtinSquare
