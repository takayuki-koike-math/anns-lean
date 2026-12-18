module

public import Oka.QuotientSpaceSquare
public import Oka.SquareArtinPushout

/-! The constructed square satisfies the pushout and all jet tests on local rings, without flatness hypotheses. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.QuotientSpace
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf StalkRing RegularSequence IdealFamily Cartan BaseSquare TraceTensor
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {R : TopCat.Sheaf RingCat.{0} (TopCat.of X)}
variable {S : TopCat.Sheaf RingCat.{0} (TopCat.of Y)}
variable {A : Functions X} {B : Functions Y}
variable {T : Thickening R A} {D : Thickening S B}
variable {f : TopCat.of X ⟶ TopCat.of Y} {g : Grauert.Map A B f}
variable (u : Layers.Lift T D g) (F : Ideals S)
variable (a : Atlas A) (b : Atlas B) (h : Local F)

theorem quotientRings (p : zeros F) (z : Fiber (toBase u F) p) :
    QuotientRings u (vertical u F a b h) (base D F b h) (square u F a b h) p z := by
  rcases z with ⟨x,e⟩
  change toBase u F x = p at e
  subst p
  let z : Fiber (toBase u F) (toBase u F x) := ⟨x,rfl⟩
  let r : stalk S (f x.val) →+* stalk R x.val :=
    alongHom u.σ (f x.val) (onFibre (square u F a b h) (toBase u F x) z)
  have t : r = pullAt u x.val := by
    ext s
    obtain ⟨U,_,hu,v,rfl⟩ := StalkRing.repr s (show f x.val ∈ (⊤ : Opens Y) from trivial)
    rw [pullAt_germ]
    exact along_germ u.σ (f x.val) (onFibre (square u F a b h) (toBase u F x) z) hu v
  unfold QuotientRings
  extract_lets
  let _ := StalkRing.ring T x.val
  let _ := StalkRing.ring D (f x.val)
  refine ⟨ClosedQuotient.pull_surjective D F b h (toBase u F x),
    ClosedQuotient.pull_surjective T (IdealFamily.pulled u F) a (h.pulled u) x,?_⟩
  change RingHom.ker (pullAt (total u F a h) x) ≤
    Ideal.map r (RingHom.ker (pullAt (base D F b h) (toBase u F x)))
  rw [t,total,base,ClosedQuotient.pull_kernel,ClosedQuotient.pull_kernel]
  exact le_rfl

theorem ringPushout (p : zeros F) (z : Fiber (toBase u F) p) :
    RingPushout u (vertical u F a b h) (base D F b h) (square u F a b h) p z :=
  pushout_of_quotient _ _ _ _ p z (quotientRings u F a b h p z)

theorem jets (p : zeros F) :
    JetSquare u (vertical u F a b h) (base D F b h) (square u F a b h) p :=
  jets_of_quotient _ _ _ _ p (fibre_bijective u F a b h p) (quotientRings u F a b h p)
end Oka.Grauert.QuotientSpace
