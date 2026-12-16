module

public import Oka.FormalLiftsApproximation

/-! Formal liftability detects the actual image on each derived stalk. There is no need to choose compatible solutions, and any unbounded sequence of orders suffices. -/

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

omit [LocallyCompactSpace X] [SecondCountableTopology X]
    [LocallyCompactSpace Y] [SecondCountableTopology Y] in
theorem solves_of_eq {v : E u q c p N} {x : E u q c p M} (h : pushMap u q c p w x = v)
    (n : ℕ) : Solves u w q c p P a hp v n :=
  ⟨specialize u M q c p P a hp n x,by rw [← natural,h]⟩

include a b hf hM hk hN

include hp in
theorem cofinal (hi : I ≠ ⊤) (v : E u q c p N) :
    (∃ x, pushMap u q c p w x = v) ↔
      ∀ n : ℕ, ∃ j ≥ n, Solves u w q c p P a hp v j := by
  refine ⟨fun ⟨_,e⟩ n => ⟨n,le_rfl,solves_of_eq u w q c p P a hp e n⟩,?_⟩
  intro h
  apply image_closed D b c p I (((direct u.σ).rightDerived q).map w)
    (grauert_on_support u a b hf hM q).1 (grauert_on_support u a b hk hN q) hi
  intro n
  obtain ⟨r,hr⟩ := approximation u w c p P a b hf hM hk hN hp n
  obtain ⟨j,hj,he⟩ := h r
  exact hr j hj q v he

include hp in
theorem local_iff (hi : I ≠ ⊤) (v : E u q c p N) :
    (∃ x, pushMap u q c p w x = v) ↔
      ∀ n : ℕ, Solves u w q c p P a hp v n :=
  ⟨fun ⟨_,e⟩ => solves_of_eq u w q c p P a hp e,
    fun h => (cofinal u w q c p P a b hf hM hk hN hp hi v).mpr
      (fun n => ⟨n,le_rfl,h n⟩)⟩

theorem point_iff (v : E u q c p N) :
    (∃ x, pushMap u q c p w x = v) ↔ ∀ n : ℕ,
      ∃ x : (fibreSheaf u M p (coordinates D b p) n).H q,
        Sheaf.H.map (fibre u w p (coordinates D b p) n) q x = toLevel u N q c p a b n v :=
  local_iff u w q c p (coordinates D b p) a b hf hM hk hN
    (coordinates_closed D b p) (maximal_ne_top p D b) v
end Oka.Grauert.FormalLifts
