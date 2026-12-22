module

public import ANNSUedaBridge.FormalIVGamma

/-! # ANNS IV.2.14. Finite-level transitions on inverse-image sections -/

@[expose] public section
noncomputable section
open Function Set
open scoped Classical
namespace ANNS.ChapterIV.SteinLimit
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 240000
set_option maxRecDepth 5200

open CategoryTheory Opposite AlgebraicGeometry TopologicalSpace Filter Topology
open ANNS.ChapterII Ringed ANNS.ChapterIII ComplexGeometry AnalyticGeometry
open Coherence QuotientCoherence
open ANNS.ChapterIV.JetTopology
open FormalPrinciple.Change

namespace Compact
variable {R : LocRingSpC} {K L M : Set R.space} {U V : Opens R.space} {x : R.space}
open Intrinsic

variable {m n j : ℕ}

def gammaLower (h : IsFormal R) (k : IsCompact K) (e : m ≤ n) :
    Gamma R K n →+* Gamma R K m :=
  (gammaEquiv h k m).toRingHom.comp
    ((recut R K e).comp (gammaEquiv h k n).symm.toRingHom)

theorem gammaLower_apply (h : IsFormal R) (k : IsCompact K) (e : m ≤ n)
    (s : Stage R K n) :
    gammaLower h k e (gammaEquiv h k n s) = gammaEquiv h k m (recut R K e s) :=
  congrArg (fun t => gammaEquiv h k m (recut R K e t)) ((gammaEquiv h k n).symm_apply_apply s)

theorem gammaLower_germ (h : IsFormal R) (k : IsCompact K) (e : m ≤ n)
    (s : Gamma R K n) (x : R.space) (hx : x ∈ K) :
    Near.traceGerm (stage R m) (onStage R K m) ⟨place R m x,hx⟩ (gammaLower h k e s) =
      finiteStalk R m (place R m x) (Tower.lower _ e
        ((finiteStalk R n (place R n x)).symm
          (Near.traceGerm (stage R n) (onStage R K n) ⟨place R n x,hx⟩ s))) := by
  obtain ⟨a,rfl⟩ := (gammaEquiv h k n).surjective s
  rw [gammaLower_apply]
  refine (gamma_germ h k m (recut R K e a) x hx).trans ?_
  exact congrArg (fun z => finiteStalk R m (place R m x) (Tower.lower _ e z))
    ((finiteStalk R n (place R n x)).eq_symm_apply.mpr (gamma_germ h k n a x hx).symm)

theorem gammaLower_self (h : IsFormal R) (k : IsCompact K) (s : Gamma R K n) :
    gammaLower h k (le_refl n) s = s := by
  obtain ⟨a,rfl⟩ := (gammaEquiv h k n).surjective s
  rw [gammaLower_apply]
  exact congrArg (gammaEquiv h k n) (JetStage.recut_self a)

theorem gammaLower_comp (h : IsFormal R) (k : IsCompact K) (u : m ≤ n)
    (v : n ≤ j) (s : Gamma R K j) :
    gammaLower h k u (gammaLower h k v s) = gammaLower h k (u.trans v) s := by
  obtain ⟨a,rfl⟩ := (gammaEquiv h k j).surjective s
  rw [gammaLower_apply,gammaLower_apply,gammaLower_apply]
  exact congrArg (gammaEquiv h k m) (JetStage.recut_comp u v a)

theorem gamma_natural (h : IsFormal R) (k : IsCompact K) (l : IsCompact L)
    (i : K ⊆ L) (e : m ≤ n) (s : Gamma R L n) :
    gammaLower h k e (gammaCut h k l i n s) =
      gammaCut h k l i m (gammaLower h l e s) := by
  obtain ⟨a,rfl⟩ := (gammaEquiv h l n).surjective s
  rw [gammaCut_apply,gammaLower_apply,gammaLower_apply,gammaCut_apply]
  rfl

end Compact

end ANNS.ChapterIV.SteinLimit
