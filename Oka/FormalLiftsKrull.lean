module

public import Oka.PointFormalFunctions

/-! The image of a morphism on coherent stalks is closed for every proper ideal. Pass to the coherent cokernel and use the Krull intersection theorem. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.FormalLifts
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf Cartan Stein.Open ComplexStalk StalkRing StalkModule Adic Locality LocalAdic
variable {Y : Type} [TopologicalSpace Y] {B : Functions Y}
variable {S : TopCat.Sheaf RingCat.{0} (TopCat.of Y)}
variable {L K : SheafOfModules.{0} S}
variable (D : Thickening S B) (b : Atlas B)
variable (c : ℂ →+* Coeff S ⊤) (p : Y) (I : Ideal (stalk S p))

def InPower (L : SheafOfModules.{0} S) (n : ℕ) (v : G c L p) : Prop :=
  let _ := structureAt c L p
  v ∈ I^n • (⊤ : Submodule (stalk S p) (G c L p))

theorem preserve (e : K ⟶ L) {n : ℕ} {v : G c K p} (h : InPower c p I K n v) :
    InPower c p I L n (morph c p e v) := by
  let _ := structureAt c K p
  let _ := structureAt c L p
  unfold InPower at *
  refine Submodule.smul_induction_on (p := fun y => morph c p e y ∈
    I^n • (⊤ : Submodule (stalk S p) (G c L p))) h ?_ ?_
  · intro z hz x _
    rw [show morph c p e (z • x) = z • morph c p e x from act_natural c p e z x]
    exact Submodule.smul_mem_smul hz Submodule.mem_top
  · intro x y hx hy
    rw [map_add]
    exact Submodule.add_mem _ hx hy

include D b

theorem separated (hL : L.IsFiniteType) (hi : I ≠ ⊤) (v : G c L p)
    (h : ∀ n : ℕ, InPower c p I L n v) : v = 0 := by
  let _ := StalkRing.ring D p
  let _ := structureAt c L p
  change v ∈ (⊥ : Submodule (stalk S p) (G c L p))
  rw [← StalkModule.krull c L p D b hL I hi]
  rw [Submodule.mem_iInf]
  exact h

theorem image_closed (e : K ⟶ L) (hK : K.IsFiniteType) (hL : Coherent S L)
    (hi : I ≠ ⊤) (v : G c L p) (h : ∀ n : ℕ, ∃ x : G c K p,
      InPower c p I L n (v - morph c p e x)) :
    ∃ x, morph c p e x = v := by
  apply (ComplexStalk.exact c p (ShortComplex.exact_cokernel e) v).mp
  apply separated D b c p I (cokernel_coherent e hK hL).1 hi
  intro n
  obtain ⟨x,hx⟩ := h n
  have k := preserve c p I (cokernel.π e) hx
  rw [map_sub,zero_morph c (cokernel.condition e),sub_zero] at k
  exact k
end Oka.Grauert.FormalLifts
