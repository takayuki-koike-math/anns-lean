module

public import Oka.RegularFibre
public import Oka.LocalTopChange

/-! Regular systems of germs represented by sections over an open neighbourhood. We use its germs in the original local ring. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.LocalBase
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf Cartan Parameter ComplexStalk Adic StalkRing StalkModule RingTheory.Sequence Stein.Open Locality LocalAdic RegularSequence
variable {Y : Type} [TopologicalSpace Y] {B : Functions Y}
variable {S : TopCat.Sheaf RingCat.{0} (TopCat.of Y)}
variable {D : Thickening S B} {p : Y} (U : Opens Y) (x : U)

theorem transfer {R₁ R₂ E₁ E₂ : Type} [CommRing R₁] [CommRing R₂]
    [AddCommGroup E₁] [AddCommGroup E₂] [Module R₁ E₁] [Module R₂ E₂]
    (φ : R₁ →+* R₂) (e : E₁ ≃+ E₂) (h : ∀ t v, e (t • v) = φ t • e v)
    (l : List R₁) :
    IsWeaklyRegular E₁ l ↔ IsWeaklyRegular E₂ (l.map φ) :=
  e.isWeaklyRegular_congr (List.forall₂_map_right_iff.mpr
    (List.forall₂_same.mpr (fun t _ => h t)))

def localGerms (l : List (Coeff (Open.ring U S) ⊤)) : List (stalk S x.val) :=
  (l.map (global (Open.ring U S) x)).map (StalkRing.fromOpen S U x)

variable (D)

theorem span_germs (l : List (Coeff (Open.ring U S) ⊤)) :
    let _ := StalkRing.ring D x.val
    Ideal.ofList (localGerms U x l) = Locality.generated x l := by
  let _ := StalkRing.ring D x.val
  let _ := StalkRing.ring (openThick D U) x
  let _ := Adic.ring (openThick D U)
  change Ideal.ofList ((l.map (global (Open.ring U S) x)).map
    (StalkRing.fromOpen S U x).toRingHom) = _
  rw [← Ideal.map_ofList,← Ideal.map_ofList]
  rfl

def RegularAt (l : List (Coeff (Open.ring U S) ⊤)) : Prop :=
  let _ := StalkRing.ring D x.val
  IsWeaklyRegular (stalk S x.val) (localGerms U x l)

theorem regular_iff (l : List (Coeff (Open.ring U S) ⊤)) :
    RegularAt D U x l ↔ BaseRegular (openThick D U) x l := by
  let _ := StalkRing.ring D x.val
  let _ := StalkRing.ring (openThick D U) x
  let e := StalkRing.fromOpen S U x
  exact (transfer e.toRingHom e.toAddEquiv (fun t v => e.map_mul t v)
    (l.map (global (Open.ring U S) x))).symm

variable {D} (P : Equations S p (maximal D p))

theorem spans : Spans (openThick D P.U) P.x P.list :=
  (spans_iff (openThick D P.U) P.x).mpr P.is_maximal

abbrev RegularSystem := RegularAt D P.U P.x P.list

theorem generated :
    let _ := StalkRing.ring D p
    Ideal.ofList (localGerms P.U P.x P.list) = maximal D p :=
  (span_germs D P.U P.x P.list).trans P.span
end Oka.Grauert.LocalBase
