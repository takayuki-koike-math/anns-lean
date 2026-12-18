import ANNS.ChapterIII.OrdersOfVanishing

noncomputable section

open CategoryTheory TopologicalSpace Set
open ANNS.ChapterII ANNS.ChapterII.Ringed
open ANNS.ChapterIII ANNS.ChapterIII.ComplexGeometry
open ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry
open VanishingOrder AnalyticGeometry.Codimension LocalEquation Along
open scoped Classical ENat Weierstrass

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {ι : Type} [Fintype ι] {k : ℕ} {R : LocRingSpC} {x : R.space}

example {a : LocalRing R x} :
    (k : ℕ∞) ≤ pointOrder a ↔ a ∈ IsLocalRing.maximalIdeal (LocalRing R x) ^ k :=
  le_pointOrder

example {f : Hardy.W ι → ℂ} {P : FormalMultilinearSeries ℂ (Hardy.W ι) ℂ}
    (h : HasFPowerSeriesAt f P 0) (j : ι) :
    pointOrder (Oka.HolGerm.ofFun f h.analyticAt) = taylorOrder (Hardy.coefficients P) ∧
      emultiplicity (axis j) (Oka.HolGerm.ofFun f h.analyticAt) = normalOrder j (Hardy.coefficients P) :=
  ⟨(taylorOrder_eq h).symm,normal_order j h⟩

example :
    let z := axis (0 : Fin 2)
    let w := axis (1 : Fin 2)
    pointOrder (z^2 * w^3) = 5 ∧
    emultiplicity z (z^2 * w^3) = 2 ∧ emultiplicity w (z^2 * w^3) = 3 :=
  example_2_62

variable {A : Set R.space} {U : Opens R.space} (ha : Hypersurface R A)
  (hi : Components.Irreducible R A) (f : Sections R.space ⊤)

include ha hi

example (hx : x ∈ A) {Q : SetGerm R x} (hq : Branches.Component R x (setGerm R x A) Q) :
    order (germIdeal R x Q) ((Along.Family.ofSection R f).germ x) = Along.ord R A f :=
  branch_order ha hi _ hx hq

example (hu : (A ∩ U).Nonempty) {t : Sections R.space U} (ht : Generates (vanishing R A) t) :
    Along.ord R A f = k ↔ ∃ g, cut le_top f = t ^ k * g ∧ ∃ y : U, y.val ∈ A ∧ R.value y g ≠ 0 :=
  section_exponent ha hi hu ht

example [PreconnectedSpace R.space] (hf : f ≠ 0) : Along.ord R A f ≠ ⊤ :=
  mt (ord_top ha hi).mp hf
