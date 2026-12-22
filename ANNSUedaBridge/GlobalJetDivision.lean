module

public import ANNSUedaBridge.GlobalJetLayer

/-! # ANNS IV.6.7. Dividing a jet in the top layer by an n-th power. -/

@[expose] public section
open Set Filter Function CategoryTheory
open scoped Topology Manifold ContDiff
open Ueda Ueda.Geometry Ueda.Formal TopologicalSpace
namespace ANNS.ChapterIV.SmoothCurve
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 240000
set_option maxRecDepth 4820
variable {X : Type} [TopologicalSpace X] [ChartedSpace (ℂ × ℂ) X]
  [IsManifold 𝓘(ℂ, ℂ × ℂ) ∞ X] {C : Set X} {p : X}

namespace Line.GlobalJet
variable {m n k : ℕ} {J : Type} {Ω : Set X}

theorem cancel_power {R : Type*} [CommRing R] (I : Ideal R) (w : R)
    (hg : Ideal.span {w} = I) (hm : Injective (fun a => a * w)) (b : R) (n : ℕ) :
    w^n * b ∈ I^(n+1) ↔ b ∈ I := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ w,mul_right_comm,mul_generator_mem_power_succ_iff I w hg hm,ih]

def value (p : C) : Stalk p.val →+* ℂ :=
  (pointValue C 0 p).comp (Ideal.Quotient.mk _)

omit [IsManifold 𝓘(ℂ,ℂ × ℂ) ∞ X] in
theorem value_zero {p : C} {u : Stalk p.val} (hu : u ∈ ideal C p.val) : value p u = 0 := by
  have hv : Ideal.Quotient.mk (ideal C p.val ^ (0+1)) u = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (by simpa only [zero_add,pow_one] using hu)
  exact (congrArg (pointValue (E := ℂ × ℂ) C 0 p) hv).trans (map_zero _)

def DividesAt (s : layer C n) (p : C) (w a : Stalk p.val) :=
  ev p n s.val = Ideal.Quotient.mk _ (w^n * a)

variable (A : System C J Ω) (p : C) (i : J) (hi : p.val ∈ A.domain i)

theorem divides (s : layer C n) :
    ∃ a, DividesAt s p (germ A.toCover i p.val hi) a := by
  obtain ⟨v,hv,e⟩ := representative s p
  have hg : ideal C p.val = Ideal.span {germ A.toCover i p.val hi} :=
    (A.generates i p.val ⟨p.property,hi⟩).symm
  rw [hg,Ideal.span_singleton_pow] at hv
  obtain ⟨a,rfl⟩ := Ideal.mem_span_singleton.mp hv
  exact ⟨a,e.symm⟩

def leading (s : layer C n) := value p (divides A p i hi s).choose

theorem leading_value (h : interior C = ∅) (s : layer C n) (a : Stalk p.val)
    (he : DividesAt s p (germ A.toCover i p.val hi) a) : leading A p i hi s = value p a := by
  let w := germ A.toCover i p.val hi
  let b := (divides A p i hi s).choose
  have hm : w^n * b - w^n * a ∈ ideal C p.val ^ (n+1) :=
    Ideal.Quotient.eq.mp ((show ev p n s.val = Ideal.Quotient.mk _ (w^n * b) from
      (divides A p i hi s).choose_spec).symm.trans he)
  rw [← mul_sub,cancel_power _ w (A.generates i _ ⟨p.property,hi⟩) (cancel_germ h _ _ _ _)] at hm
  exact sub_eq_zero.mp ((map_sub (value p) b a).symm.trans (value_zero hm))

end Line.GlobalJet

end
end ANNS.ChapterIV.SmoothCurve
