module

public import ANNS.ChapterIII.DivisorPullOpen
public import ANNS.ChapterIII.TotalEquiv
public import ANNS.ChapterIII.WeilCartier

/-! # ANNS III.2.68. Cartier classes along open immersions and powers under the Weil comparison. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
namespace ANNS.ChapterIII.ComplexGeometry

open AlgebraicGeometry ANNS.ChapterII ANNS.ChapterII.Ringed ComplexTangent Filter Set
open scoped Topology Manifold ContDiff Classical
open Coherence ANNS.ChapterII.SheafModules

variable {R T : LocRingSpC} {x : R.space} {U V W : Opens R.space} {n m k : ℕ}

namespace AnalyticGeometry

open QuotientCoherence (germAt germAt_res)

variable {A B : Set R.space} {D : Opens (H n)}

open LocalCoordinates

namespace Cartier

open LocalEquation Fractions
open scoped nonZeroDivisors

variable {S B : Type} [CommRing S] [CommRing B] {q : Class S} {v : Class B} {φ : S →+* B}

theorem Carries.pow (h : Carries φ q v) (n : ℕ) : Carries φ (q^n) (v^n) := by
  induction n with
  | zero => rw [pow_zero,pow_zero]; exact one _
  | succ n ih => rw [pow_succ,pow_succ]; exact ih.mul h

theorem Carries.zpow (h : Carries φ q v) (m : ℤ) : Carries φ (q^m) (v^m) := by
  cases m with
  | ofNat n => exact_mod_cast h.pow n
  | negSucc n => rw [zpow_negSucc,zpow_negSucc];exact (h.pow _).inv

theorem Carries.reverse (e : S ≃+* B) (h : Carries e.toRingHom q v) :
    Carries e.symm.toRingHom v q := by
  obtain ⟨a,b,ha,hb,h,k,rfl,rfl⟩ := h
  refine ⟨e a,e b,h,k,regular_map e.symm h,regular_map e.symm k,rfl,?_⟩
  exact congrArg₂ (· / ·) (Pullback.pos_eq _ ha (e.symm_apply_apply a))
    (Pullback.pos_eq _ hb (e.symm_apply_apply b))

theorem toWeil_zpow (h : IsComplexManifold R) (D : Divisor R) (m : ℤ) :
    toWeil h (D^m) = m • toWeil h D :=
  congrArg Multiplicative.toAdd (map_zpow (weilEquiv h) D m)

namespace Pullback

variable (i : T ⟶ R) [LocallyRingedSpace.IsOpenImmersion i.val]

theorem full_open : Full i := fun p _ ha ↦ regular_map (openStalk i p) ha

/-- Transport data on U to an open subspace whose image lies inside U. -/
def onOpen (e : ∀ p : T.space, i.val.base p ∈ U) (d : Section R U) : Divisor T :=
  restrict (show ⊤ ≤ pre i U from fun p _ ↦ e p) ((full_open i).sections d)

theorem onOpen_val (e : ∀ p : T.space, i.val.base p ∈ U) (d : Section R U) (p : T.space) :
    Carries (sharp i p) (d.val ⟨_,e p⟩) (value T p (onOpen i e d)) :=
  (full_open i).evaluate d ⟨p,e p⟩

theorem onOpen_iff (e : ∀ p : T.space, i.val.base p ∈ U) (d : Section R U) (p : T.space)
    {a : Fiber R (i.val.base p)} {b : Fiber T p} (h : Carries (sharp i p) a b) :
    value T p (onOpen i e d) = b ↔ d.val ⟨_,e p⟩ = a := by
  have h' := onOpen_val i e d p
  constructor
  · intro he
    rw [he] at h'
    exact (Carries.reverse (openStalk i p) h').unique (Carries.reverse (openStalk i p) h)
  · intro he
    rw [he] at h'
    exact h'.unique h

end Pullback

end Cartier

end AnalyticGeometry

end ANNS.ChapterIII.ComplexGeometry
