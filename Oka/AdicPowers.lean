module

public import Oka.AdicInduction
public import Oka.AdicCofinal
public import Oka.PrincipalWindows

/-! Simultaneous comparison estimates for the actual powers of any ideal given by finitely many global generators. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Adic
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
variable {l m r : List (Coeff S ⊤)}
variable {z w t : Coeff S ⊤}
variable (M) (c : ℂ →+* Coeff S ⊤) (p : Y)
variable (a : Atlas A) (b : Atlas B)
variable [T2Space X] [LocallyCompactSpace X] [SecondCountableTopology X]
variable [T2Space Y] [LocallyCompactSpace Y] [SecondCountableTopology Y]
variable (hf : ProperSupport f M) (hM : Coherent R M)


include a b hf hM

theorem one_parameter (z : Coeff S ⊤) (n : ℕ) :
    ∃ d k : ℕ, Detects u M c p (z^(d+n)) (z^n) ∧
      Lifts u M c p (pow_add z k (d+n)) := by
  obtain ⟨d,k,h⟩ := Principal.uniform_window u M z c p a b hf hM
  refine ⟨d,d+k,?_,?_⟩
  · intro q x hx
    have e := (h q).1 n (Submodule.Quotient.mk x) (by rw [adicMap_mk]; exact hx)
    rw [reductions,Submodule.mapQ_apply,LinearMap.id_apply,Submodule.Quotient.mk_eq_zero] at e
    exact e
  · intro q
    rintro _ ⟨x,rfl⟩
    obtain ⟨y,hy⟩ := ((h q).2 k le_rfl (d+n)).le ⟨x,rfl⟩
    obtain ⟨y,rfl⟩ := Submodule.Quotient.mk_surjective _ y
    exact ⟨y,(adicMap_mk u M z q c p (d+n) y).symm.trans hy⟩

theorem pure_estimate (l : List (Coeff S ⊤)) (n : ℕ) :
    ∃ j ≥ n, Estimate u M c p (purePowers l j) (purePowers l n) := by
  induction l generalizing M with
  | nil => exact ⟨n,le_rfl,empty u M c p⟩
  | cons z l ih =>
    obtain ⟨d,k,hd,hk⟩ := one_parameter u M c p a b hf hM z n
    let m := k+(d+n)
    obtain ⟨i,hi,he⟩ := ih (fibre u M (z^m))
      (hf.mono (fibre_support u M _)) (fibre_coherent u M _ hM)
    have hs := prepend u M c p (pow_add z d n) hk hd he
    refine ⟨max m i,hi.trans (le_max_right _ _),hs.deeper ?_⟩
    obtain ⟨v,hv⟩ := Nat.exists_eq_add_of_le (le_max_left m i)
    have hx : z^(max m i) = z^v * z^m := by rw [hv,add_comm,pow_add]
    exact (pure_le l (le_max_right m i)).cons hx

theorem estimate (l : List (Coeff S ⊤)) (n : ℕ) :
    ∃ j ≥ n, Estimate u M c p (mixed l j) (mixed l n) := by
  obtain ⟨k,_,he⟩ := pure_estimate u M c p a b hf hM l n
  exact ⟨l.length*k+1+n,by omega,
    (he.shallower (pure_mixed l n)).deeper
      (mixed_pure (fun x y => D.comm x y) l k (by omega))⟩

end Oka.Grauert.Adic
