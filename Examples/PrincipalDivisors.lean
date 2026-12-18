import ANNS.ChapterIII.PrincipalDivisors

noncomputable section

open CategoryTheory TopologicalSpace
open ANNS.ChapterII ANNS.ChapterII.Ringed
open ANNS.ChapterIII.ComplexGeometry ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry
open LocalEquation Fractions Principal

variable {R : LocRingSpC} {U V : Opens R.space}

-- The kernel and transition functions make sense without smoothness.
example : (Cartier.principal R U).ker = (holUnits R U).range := Cartier.kernel _ _

example {D : Cartier.Divisor R} {f : (M R U)ˣ} {g : (M R V)ˣ}
    (hf : Cartier.Defines D f) (hg : Cartier.Defines D g) :
    ∃! a : (Sections R.space (U ⊓ V))ˣ,
      holUnits R (U ⊓ V) a = resUnit inf_le_left f / resUnit inf_le_right g :=
  hf.overlap hg inf_le_left inf_le_right

variable (h : IsComplexManifold R)

include h

example {a b : Sections R.space U} (ha : Regular R a) (hb : Regular R b) :
    divisorOn h (liftUnit ha / liftUnit hb) = divisorOn h (liftUnit ha) - divisorOn h (liftUnit hb) :=
  divisorOn_div h _ _

example (f : (M R U)ˣ) : divisorOn h f = 0 ↔ f ∈ (holUnits R U).range :=
  divisorOn_ker h f

example (f : (M R U)ˣ) : Weil.Effective (divisorOn h f) ↔ Holomorphic f.val :=
  divisorOn_effective h f

example (D : Weil.Divisor R) : Cartier.toWeil h (Cartier.ofWeil h D) = D :=
  Cartier.toWeil_ofWeil h D

example (D : Weil.Divisor R) (x : R.space) :
    ∃ (V : Opens R.space), x ∈ V ∧ ∃ f : (M R V)ˣ, divisorOn h f = restrictTo h V D :=
  local_meromorphic h D x

example (D : Weil.Divisor R) (hd : Weil.Effective D) (x : R.space) :
    ∃ (V : Opens R.space), x ∈ V ∧ ∃ (a : Sections R.space V) (ha : Regular R a),
      divisorOn h (liftUnit ha) = restrictTo h V D :=
  local_holomorphic h hd x
