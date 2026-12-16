module

public import Oka.PrincipalFactorization

/-! Uniform pro-vanishing of the cokernel via torsion in one fixed higher direct image. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Principal
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer AnalyticSheaf Stein Horseshoe
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {A : Functions X} {B : Functions Y}
variable {f : TopCat.of X ⟶ TopCat.of Y} {p : Y} {V W U : Opens Y}
variable {R : TopCat.Sheaf RingCat.{0} (TopCat.of X)}
variable {S : TopCat.Sheaf RingCat.{0} (TopCat.of Y)}
variable {T : Thickening R A} {D : Thickening S B} {g : Map A B f}
variable (u : Layers.Lift T D g)
variable {M N : SheafOfModules.{0} R} {L : SheafOfModules.{0} S}
open Cartan Parameter ComplexStalk
variable (M) (z : Coeff S ⊤) (q : ℕ) (c : ℂ →+* Coeff S ⊤) (p : Y)


def Stops (D : Thickening S B) (c : ℂ →+* Coeff S ⊤)
    (L : SheafOfModules.{0} S) (p : Y) (z : Coeff S ⊤) (k : ℕ) : Prop :=
  ∀ (m : ℕ) (x : G c L p), scale D c L p (z^m) x = 0 → scale D c L p (z^k) x = 0

theorem Stops.mono {d k : ℕ} (h : Stops D c L p z d) (e : d ≤ k) : Stops D c L p z k := by
  obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le e
  intro m x h'
  rw [pow_add,scale_mul,h m x h',map_zero]

theorem obstruction_dies_at {b : ℕ} (hb : Onto u M z c p b) {k : ℕ}
    (hk : Stops D c (Parameter.image u (power u M (z^b)) (q+1)) p z k) :
    ∀ (n : ℕ) (x : G c (Parameter.image u (fibre u M (z^(b+k+n))) q) p),
      morph c p (δ u M (z^n) q) (images u M z q c p (b+k) n x) = 0 := by
  intro n x
  have e : z^(b+k+n) = z^b*z^(k+n) := by rw [Nat.add_assoc,pow_add]
  have e' := pow_add z (b+k) n
  obtain ⟨v,hv⟩ := hb (k+n) _ (pull_factor u e) (q+1)
    (morph c p (δ u M (z^(b+k+n)) q) x)
  change morph c p (raiseMap u M (q+1) e) v = _ at hv
  have hz : scale D c (Parameter.image u (power u M (z^b)) (q+1)) p (z^k) v = 0 := by
    apply hk (b+k+n)
    rw [scale,← raise_kill u M (q+1) e,ComplexStalk.comp,hv,ComplexStalk.comp,
      zero_morph c (right u M (z^(b+k+n)) q).zero,map_zero]
  rw [images,← ComplexStalk.comp,transition_delta,ComplexStalk.comp,← hv,← ComplexStalk.comp,
    raise_lower u M (z^k) (q+1) e e' (pow_add z k n),ComplexStalk.comp]
  unfold scale at hz
  rw [hz,map_zero]

theorem range_at {b : ℕ} (hb : Onto u M z c p b) {k : ℕ}
    (hk : Stops D c (Parameter.image u (power u M (z^b)) (q+1)) p z k) :
    ∀ n : ℕ, (images u M z q c p (b+k) n).range = (adicMap u M z q c p n).range := by
  have hd := obstruction_dies_at u M z q c p hb hk
  intro n
  apply le_antisymm
  · rintro _ ⟨x,rfl⟩
    obtain ⟨y,hy⟩ := (ComplexStalk.exact c p (middle u M (z^n) q).exact _).mp (hd n x)
    exact ⟨Submodule.Quotient.mk y,(adicMap_mk u M z q c p n y).trans hy⟩
  · rintro _ ⟨x,rfl⟩
    obtain ⟨x,rfl⟩ := Submodule.Quotient.mk_surjective _ x
    refine ⟨adicMap u M z q c p (b+k+n) (Submodule.Quotient.mk x),?_⟩
    rw [compatible,reductions,Submodule.mapQ_apply,LinearMap.id_apply]

theorem pro_cokernel {b : ℕ} (hb : Onto u M z c p b) (a : Atlas B)
    (h : (Parameter.image u (power u M (z^b)) (q+1)).IsFiniteType) :
    ∃ d : ℕ, ∀ n : ℕ, (images u M z q c p d n).range = (adicMap u M z q c p n).range := by
  obtain ⟨k,hk⟩ := stable c D a p z h
  exact ⟨b+k,range_at u M z q c p hb hk⟩

end Oka.Grauert.Principal
