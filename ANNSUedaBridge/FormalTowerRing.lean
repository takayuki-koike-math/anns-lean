module

public import ANNSUedaBridge.FormalPowerUniform

/-! # ANNS IV.6.1–4 and IV.6.15. The inverse system of all positive powers of an ideal -/

@[expose] public section
open Set Function TopologicalSpace Filter Topology
namespace ANNS.ChapterIV.JetTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1760000
set_option synthInstance.maxHeartbeats 270000
set_option Elab.async false

open CategoryTheory Opposite
open scoped Classical
namespace FormalPrinciple.Change
namespace Tower
variable {A : Type} [CommRing A] {I D E : Ideal A} {k l m n : ℕ}

abbrev Jet (I : Ideal A) (n : ℕ) := A ⧸ (I ^ (n+1))
abbrev take (I : Ideal A) (n : ℕ) : A →+* Jet I n := Ideal.Quotient.mk _
abbrev factor (h : I ^ (n+1) ≤ D ^ (m+1)) : Jet I n →+* Jet D m :=
  Ideal.Quotient.factor h
abbrev lower (I : Ideal A) (h : m ≤ n) : Jet I n →+* Jet I m :=
  factor (Ideal.pow_le_pow_right (Nat.succ_le_succ h))

theorem through (h : I ^ (n+1) ≤ D ^ (m+1)) (b : D ^ (m+1) ≤ E ^ (k+1))
    (x : Jet I n) : factor b (factor h x) = factor (h.trans b) x := by
  obtain ⟨t,rfl⟩ := Ideal.Quotient.mk_surjective x
  rfl

def limitRing (I : Ideal A) : Subring (∀ n, Jet I n) where
  carrier := {f | ∀ n m (h : m ≤ n),lower I h (f n) = f m}
  zero_mem' := fun _ _ _ => map_zero _
  one_mem' := fun _ _ _ => map_one _
  add_mem' := by
    intro f g a b n m h
    exact (map_add (lower I h) (f n) (g n)).trans (congrArg₂ (· + ·) (a n m h) (b n m h))
  mul_mem' := by
    intro f g a b n m h
    exact (map_mul (lower I h) (f n) (g n)).trans (congrArg₂ (· * ·) (a n m h) (b n m h))
  neg_mem' := by
    intro f a n m h
    exact (map_neg (lower I h) (f n)).trans (congrArg Neg.neg (a n m h))

abbrev Limit (I : Ideal A) := ↥(limitRing I)

def level (I : Ideal A) (n : ℕ) : Limit I →+* Jet I n :=
  (Pi.evalRingHom _ n).comp (limitRing I).subtype

theorem compat (s : Limit I) (h : m ≤ n) : lower I h (level I n s) = level I m s :=
  s.property n m h

theorem ext {s t : Limit I} (v : ∀ n,level I n s = level I n t) : s = t := by
  exact Subtype.ext (funext v)

def of (I : Ideal A) : A →+* Limit I where
  toFun a := ⟨fun n => take I n a,fun _ _ _ => rfl⟩
  map_zero' := ext fun _ => map_zero (take I _)
  map_one' := ext fun _ => map_one (take I _)
  map_mul' a b := ext fun _ => map_mul (take I _) a b
  map_add' a b := ext fun _ => map_add (take I _) a b

end Tower
end FormalPrinciple.Change
end
end ANNS.ChapterIV.JetTopology
