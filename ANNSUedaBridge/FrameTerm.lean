module

public import ANNSUedaBridge.FrameConstant

/-! # ANNS IV.8.7. Leading monomials glue to the full order of the chosen coordinates. -/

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

variable (A : System C J Ω) (s : layer C k)
variable [T2Space X] (h : interior C = ∅) (hc : IsCompact C)
    (hr : ReducedAnalyticCurve C)

def term (n : ℕ) (p : C) (i : J) (hi : p.val ∈ A.domain i) : Stalk p.val ⧸
    (ideal C p.val ^ (n+1)) :=
  Ideal.Quotient.mk _ (germ A.toCover i p.val hi ^ k * scalar p.val (leading A p i hi s))

include h in
theorem term_eq (ha : A.Order n) (hn : 0 < n) (p : C)
    (i j : J) (hi : p.val ∈ A.domain i) (hj : p.val ∈ A.domain j) :
    term A s n p j hj = term A s n p i hi := by
  let w := germ A.toCover i p.val hi
  let v := germ A.toCover j p.val hj
  let t := A.transition i j p.val
  let c := leading A p i hi s
  let r : ℂ →+* Stalk p.val := holomorphicConstant 𝓘(ℂ,ℂ × ℂ) {p.val}
  let q := Ideal.Quotient.mk (ideal C p.val ^ (n+1))
  have he : q (r t * v) = q w := Ideal.Quotient.eq.mpr
    (ha i j p.val ⟨p.property,hi,hj⟩)
  unfold term
  rw [coeff_change A p i hi h (ha.mono hn) s j hj]
  change q (v ^ k * r (t ^ k * c)) = q (w ^ k * r c)
  rw [map_mul r,map_pow r,← mul_assoc,mul_comm (v^k),← mul_pow,map_mul q,
    map_pow q,he,← map_pow,← map_mul]

def monomial (n : ℕ) (p : C) := term A s n p _ (mem_iUnion.mp (A.covers p.property)).choose_spec

include h in
theorem monomial_eq (ha : A.Order n) (hn : 0 < n)
    (p : C) (i : J) (hi : p.val ∈ A.domain i) :
    monomial A s n p = term A s n p i hi :=
  term_eq A s h ha hn p i _ hi (mem_iUnion.mp (A.covers p.property)).choose_spec

end Line.GlobalJet

end
end ANNS.ChapterIV.SmoothCurve
