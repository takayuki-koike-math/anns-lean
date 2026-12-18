module

public import Oka.IdealOverDescent
public import Oka.IdealMapsChange
public import Oka.IdealFamilyPowers

/-! The induced arrow on quotient coefficients commutes with coefficient maps and inclusions of ideals. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.IdealOver
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf Cartan ComplexStalk StalkModule IdealFamily JetInterpolation
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {R : TopCat.Sheaf RingCat.{0} (TopCat.of X)}
variable {S : TopCat.Sheaf RingCat.{0} (TopCat.of Y)}
variable {f : TopCat.of X ⟶ TopCat.of Y} {U V W : Opens Y}
variable (σ : Ringed.Arrow R S f)
variable (c : ℂ →+* Coeff S ⊤) (d : ℂ →+* Coeff R ⊤) (x : X)
variable {M M' : SheafOfModules.{0} S} {N N' : SheafOfModules.{0} R}
variable (v : M ⟶ push σ N)
variable {P P₁ : Ideals S} {Q Q₁ : Ideals R}

variable {A : Functions X} {B : Functions Y} (T : Thickening R A) (D : Thickening S B)
variable (h : Maps σ P Q) (l : Local Q) (k : N.IsFiniteType)

def cut : quotient c P M ⟶ push σ (quotient d Q N) :=
  descend σ c d v h _ ((l.presents T d k).kills d)

@[reassoc]
theorem cut_comm : proj c P M ≫ cut σ c d v T h l k = v ≫ (direct σ).map (proj d Q N) :=
  comm σ c d v h _ _

theorem cut_natural (a : M ⟶ M') (b : N ⟶ N') (w : M' ⟶ push σ N')
    (e : a ≫ w = v ≫ (direct σ).map b)
    (h' : Maps σ P₁ Q₁) (lm : Local P₁) (ln : Local Q₁)
    (km : M'.IsFiniteType) (kn : N'.IsFiniteType) (i : P ≤ P₁) (j : Q ≤ Q₁) :
    change D c a km lm i ≫ cut σ c d w T h' ln kn =
      cut σ c d v T h l k ≫ (direct σ).map (change T d b kn ln j) := by
  rw [← cancel_epi (proj c P M),change_comm_assoc,cut_comm,← Category.assoc,e,
    Category.assoc,cut_comm_assoc,← Functor.map_comp,← Functor.map_comp,change_comm]

theorem power (P : Ideals S) (Q : Ideals R) (h : Maps σ P Q) (n : ℕ) :
    Maps σ (IdealFamily.power D P n) (IdealFamily.power T Q n) := by
  intro x
  let _ := StalkRing.ring D (f x)
  let _ := StalkRing.ring T x
  have m : Ideal.map (Ringed.scalar σ x) (P (f x)) ≤ Q x :=
    Ideal.map_le_iff_le_comap.mpr (fun _ hs => h x _ hs)
  change ∀ s ∈ P (f x) ^ n, Ringed.scalar σ x s ∈ Q x ^ n
  intro s hs
  have i : Ideal.map (Ringed.scalar σ x) (P (f x) ^ n) ≤ Q x ^ n := by
    rw [Ideal.map_pow]
    exact Ideal.pow_right_mono m n
  exact i (Ideal.mem_map_of_mem _ hs)
end Oka.Grauert.IdealOver
