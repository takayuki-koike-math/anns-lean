module

public import Oka.ChangeScalarsResidue

/-! The R-bilinear map that reads a tensor modulo the source ideal. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.ChangeScalars
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open IsLocalRing TensorProduct
variable {R S : Type} [CommRing R] [CommRing S]
variable {M N P Q : Type} [AddCommGroup M] [AddCommGroup N] [AddCommGroup P] [AddCommGroup Q]
variable [Module R M] [Module S N] [Module R P] [Module S Q]
variable {φ : R →+* S} (v : M →ₛₗ[φ] N)
open scoped TensorProduct

/-- Surjectivity modulo the target ideal and injectivity on residue classes.
The separate forward inclusion follows in applications from the square. -/
structure QuotientTest (φ : R →+* S) (I : Ideal R) (J : Ideal S) : Prop where
  onto : ∀ s : S, ∃ r, s - φ r ∈ J
  reflect : ∀ r, φ r ∈ J → r ∈ I

variable {I : Ideal R} {J : Ideal S} (h : QuotientTest φ I J)

def rep (s : S) : R := (h.onto s).choose

theorem rep_spec (s : S) : s - φ (rep h s) ∈ J := (h.onto s).choose_spec

theorem diff (s : S) (x : R) (e : s - φ x ∈ J) :
    rep h s - x ∈ I := by
  apply h.reflect
  rw [map_sub,show φ (rep h s) - φ x = (s - φ x) - (s - φ (rep h s)) by abel]
  exact J.sub_mem e (rep_spec h s)

theorem reduce (r s : R) (e : r - s ∈ I) (x : M) :
    (I • (⊤ : Submodule R M)).mkQ (r • x) = (I • (⊤ : Submodule R M)).mkQ (s • x) := by
  apply (Submodule.Quotient.eq _).mpr
  rw [← sub_smul]
  exact Submodule.smul_mem_smul e Submodule.mem_top

def bilinear (M : Type) [AddCommGroup M] [Module R M] :
    let _ := φ.toAlgebra
    S →ₗ[R] M →ₗ[R] (M ⧸ (I • (⊤ : Submodule R M))) := by
  let _ := φ.toAlgebra
  let L := I • (⊤ : Submodule R M)
  exact {
    toFun := fun s => (rep h s) • L.mkQ
    map_add' := by
      intro s t
      ext x
      change rep h (s+t) • L.mkQ x = rep h s • L.mkQ x + rep h t • L.mkQ x
      rw [← add_smul,← map_smul,← map_smul]
      refine reduce _ _ (diff h _ _ ?_) x
      rw [map_add,add_sub_add_comm]
      exact J.add_mem (rep_spec h s) (rep_spec h t)
    map_smul' := by
      intro r s
      ext x
      change rep h (r • s) • L.mkQ x = r • (rep h s • L.mkQ x)
      rw [← mul_smul,← map_smul,← map_smul]
      refine reduce _ _ (diff h _ _ ?_) x
      change φ r * s - φ (r * rep h s) ∈ J
      rw [map_mul,← mul_sub]
      exact J.mul_mem_left _ (rep_spec h s) }
end Oka.Grauert.ChangeScalars
