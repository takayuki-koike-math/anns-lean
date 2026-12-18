module

public import Oka.AmbientJetCoordinates

/-! The first-order substitution homomorphism in a ring with square-zero directions. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.AmbientJet
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf StalkRing Normalize Cartan AnalyticGerm AnalyticChart RegularSequence
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
variable {Y : Type} [TopologicalSpace Y] {B : Functions Y} {y : Y}
variable {Z : Set V} {u : Y → V} {v : V → Y} {I : Type} [Fintype I]
variable {D : Type} [CommRing D] (m : Param B Z u v y)
variable (a : baseStalk B y →+* D) (n : I → D)

def substJet (r : base (origin I (u y))) : D :=
  a (restriction m I r) + ∑ i, a (normal m i r) * n i

def hom (z : ∀ i j, n i * n j = 0) : base (origin I (u y)) →+* D where
  toFun := substJet m a n
  map_zero' := by simp [substJet]
  map_one' := by
    have h (i : I) : normal m i 1 = 0 := by
      simpa only [map_one] using normal_constant m 1 i
    simp [substJet,h]
  map_add' r s := by
    simp only [substJet,map_add,add_mul,Finset.sum_add_distrib]
    abel
  map_mul' r s := by
    have e : (∑ i, a (normal m i r) * n i) * (∑ j, a (normal m j s) * n j) = 0 := by
      rw [Finset.sum_mul]
      apply Finset.sum_eq_zero
      intro i _
      rw [Finset.mul_sum]
      apply Finset.sum_eq_zero
      intro j _
      rw [mul_mul_mul_comm,z,mul_zero]
    simp only [substJet,map_mul,leibniz,map_add]
    rw [add_mul,mul_add,mul_add,e,add_zero,mul_comm (∑ i, _ * n i) (a (restriction m I s)),
      add_assoc,Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    rw [add_mul,mul_assoc,mul_assoc]

variable (z : ∀ i j, n i * n j = 0)

theorem hom_scalar (b : Atlas B) (w : ℂ) :
    hom m a n z (scalar (atlas _) (pt (origin I (u y))) w) = a (scalar b y w) := by
  change substJet m a n _ = _
  simp [substJet,constant m b,normal_constant]

theorem hom_surjective
    (h : ∀ t : D, ∃ (r : baseStalk B y) (c : I → baseStalk B y),
      a r + ∑ i, a (c i) * n i = t) :
    Function.Surjective (hom m a n z) := by
  have lift (r : baseStalk B y) : ∃ t, hom m a n z t = a r := by
    obtain ⟨t,h₁,h₂⟩ := pure m I r
    refine ⟨t,?_⟩
    change substJet m a n t = _
    simp [substJet,h₁,h₂]
  have direction (i : I) : ∃ t, hom m a n z t = n i := by
    obtain ⟨t,h₁,h₂⟩ := axis m i
    refine ⟨t,?_⟩
    change substJet m a n t = _
    simp [substJet,h₁,h₂,apply_ite,ite_mul]
  intro t
  obtain ⟨r,c,rfl⟩ := h t
  obtain ⟨u,hu⟩ := lift r
  choose v hv using fun i => lift (c i)
  choose w hw using direction
  exact ⟨u + ∑ i, v i * w i,by simp only [map_add,map_sum,map_mul,hu,hv,hw]⟩
end Oka.Grauert.AmbientJet
