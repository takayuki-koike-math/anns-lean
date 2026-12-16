module

public import Oka.FormalLiftsSpecialize
public import Oka.FormalLiftsKrull

/-! A solution at a sufficiently high order gives an actual stalk vector solving the equation modulo a prescribed power. The order works for all degrees and all vectors. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.FormalLifts
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf Cartan Stein.Open ComplexStalk StalkRing StalkModule Adic Locality LocalAdic
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {A : Functions X} {B : Functions Y}
variable {R : TopCat.Sheaf RingCat.{0} (TopCat.of X)}
variable {S : TopCat.Sheaf RingCat.{0} (TopCat.of Y)}
variable {f : TopCat.of X ⟶ TopCat.of Y}
variable {T : Thickening R A} {D : Thickening S B} {g : Map A B f}
variable (u : Layers.Lift T D g) {M N : SheafOfModules.{0} R}
variable (w : M ⟶ N) (q : ℕ) (c : ℂ →+* Coeff S ⊤) (p : Y)
variable {I : Ideal (stalk S p)} (P : Equations S p I)
variable [T2Space X] [LocallyCompactSpace X] [SecondCountableTopology X]
variable [T2Space Y] [LocallyCompactSpace Y] [SecondCountableTopology Y]
variable (a : Atlas A) (b : Atlas B) (H : IsStein B)
variable (hf : ProperSupport f M) (hM : Coherent R M)
variable (hk : ProperSupport f N) (hN : Coherent R N)
variable (hp : P.closedAt D)

def Solves (v : E u q c p N) (n : ℕ) : Prop :=
  ∃ x : cohomology u M q c p P n, level u w q c p P n x = specialize u N q c p P a hp n v

omit [LocallyCompactSpace X] [SecondCountableTopology X]
    [LocallyCompactSpace Y] [SecondCountableTopology Y] in
theorem down (v : E u q c p N) {i j : ℕ} (h : i ≤ j) (e : Solves u w q c p P a hp v j) :
    Solves u w q c p P a hp v i := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le' h
  obtain ⟨x,hx⟩ := e
  exact ⟨transition u M q c p P k i x,by
    rw [← restrict_level,hx,transition_specialize]⟩

include a b hf hM hk hN hp

theorem approximation (n : ℕ) :
    ∃ r : ℕ, ∀ j ≥ r, ∀ (q : ℕ) (v : E u q c p N), Solves u w q c p P a hp v j →
      ∃ x : E u q c p M, InPower c p I (Parameter.image u N q) n (v - pushMap u q c p w x) := by
  obtain ⟨k,hk'⟩ := estimates u N c p P a hp b hk hN n
  obtain ⟨l,hl⟩ := estimates u M c p P a hp b hf hM (k+n)
  refine ⟨l+(k+n),fun j hj q v hv => ?_⟩
  obtain ⟨y,hy⟩ := down u w q c p P a hp v hj hv
  have ht : transition u M q c p P l (k+n) y ∈
      (specialize u M q c p P a hp (k+n)).range := by
    rw [← (hl l le_rfl q).2]
    exact ⟨y,rfl⟩
  obtain ⟨x,hx⟩ := ht
  refine ⟨x,(hk' k le_rfl q).1 ?_⟩
  rw [LinearMap.mem_ker,map_sub,natural,hx,← restrict_level,hy,transition_specialize,sub_self]
end Oka.Grauert.FormalLifts
