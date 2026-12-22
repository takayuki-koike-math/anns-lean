module

public import ANNSUedaBridge.FormalIVGammaLower

/-! # ANNS IV.2.14. Universal property for the inverse images on a compact set -/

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

variable {m n : ℕ}

def project (h : IsFormal R) (k : IsCompact K) (n : ℕ) : B R K →+* Gamma R K n :=
  (gammaEquiv h k n).toRingHom.comp (truncate R K n)

theorem project_apply (h : IsFormal R) (k : IsCompact K) (s : B R K) (n : ℕ) :
    project h k n s = gammaEquiv h k n (truncate R K n s) := rfl

theorem project_lower (h : IsFormal R) (k : IsCompact K) (e : m ≤ n) (s : B R K) :
    gammaLower h k e (project h k n s) = project h k m s :=
  (gammaLower_apply h k e (truncate R K n s)).trans
    (congrArg (gammaEquiv h k m) (JetStage.recut_truncate e s))

theorem project_cut (h : IsFormal R) (k : IsCompact K) (l : IsCompact L)
    (i : K ⊆ L) (s : B R L) (n : ℕ) :
    project h k n (cut i s) = gammaCut h k l i n (project h l n s) :=
  (gammaCut_apply h k l i n (truncate R L n s)).symm

theorem project_ext (h : IsFormal R) (k : IsCompact K) {s t : B R K}
    (e : ∀ n, project h k n s = project h k n t) : s = t := by
  apply Compact.ext
  intro y hy
  apply Tower.ext
  intro n
  exact congrArg (stageEval n y hy) ((gammaEquiv h k n).injective (e n))

/-- No analytic finiteness or Stein assumption enters the limit comparison. -/
theorem project_lift (h : IsFormal R) (k : IsCompact K)
    (z : ∀ n, Gamma R K n) (e : ∀ {i j} (u : i ≤ j), gammaLower h k u (z j) = z i) :
    ∃! s : B R K, ∀ n, project h k n s = z n := by
  let a (n : ℕ) := (gammaEquiv h k n).symm (z n)
  have ha (n : ℕ) : gammaEquiv h k n (a n) = z n := RingEquiv.apply_symm_apply _ _
  have hc {i j : ℕ} (u : i ≤ j) : recut R K u (a j) = a i := by
    apply (gammaEquiv h k i).injective
    rw [← gammaLower_apply,ha,e u,ha]
  let s : B R K := ⟨fun p => ⟨fun n => (a n).val p,fun _ m u =>
    congrArg (fun v : Stage R K m => v.val p) (hc u)⟩,
    fun p n => (a n).property p⟩
  have hs (n : ℕ) : project h k n s = z n := ha n
  exact ⟨s,hs,fun _ ht => project_ext h k fun n => (ht n).trans (hs n).symm⟩

theorem project_universal (h : IsFormal R) (k : IsCompact K) {A : Type*} [CommRing A]
    (f : ∀ n, A →+* Gamma R K n)
    (e : ∀ {i j} (u : i ≤ j) a, gammaLower h k u (f j a) = f i a) :
    ∃! g : A →+* B R K, ∀ n, (project h k n).comp g = f n := by
  choose g hg _ using fun a => project_lift h k (fun n => f n a) (fun u => e u a)
  let p : A →+* B R K :=
    { toFun := g
      map_zero' := project_ext h k (fun n => (hg 0 n).trans
        ((map_zero (f n)).trans (map_zero (project h k n)).symm))
      map_one' := project_ext h k (fun n => (hg 1 n).trans
        ((map_one (f n)).trans (map_one (project h k n)).symm))
      map_add' := fun a b => project_ext h k fun n => by rw [hg,map_add,map_add,hg,hg]
      map_mul' := fun a b => project_ext h k fun n => by rw [hg,map_mul,map_mul,hg,hg] }
  refine ⟨p,fun n => RingHom.ext fun a => hg a n,fun q hq => ?_⟩
  exact RingHom.ext fun a => project_ext h k fun n =>
    (DFunLike.congr_fun (hq n) a).trans (hg a n).symm

end Compact

end ANNS.ChapterIV.SteinLimit
