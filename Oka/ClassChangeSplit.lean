module

public import Oka.ClassChangeKernel
public import Oka.MatrixCutSplit

/-! Criterion over a local ring and exactness for every ideal after splitting. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Perfect
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
variable {R : Type} [CommRing R] {I J K L : Type}
variable {C E : Cochains R} {j : ℕ} {P : Ideal R} {t : R}
variable {F : Block C j I J} {G : Block C (j+1) J K} {H : Block C (j+2) K L}
variable {k T U : Type} [Field k] [AddCommGroup T] [Module k T] [AddCommGroup U] [Module k U]
variable {c : k →+* R} {D : Classes C j c T} {W : Classes E j c U}
variable {e : Arrow C E} {f : T →ₗ[k] U}
variable {A : (I → R) →ₗ[R] (J → R)} {B : (J → R) →ₗ[R] (K → R)}
variable [Module R T]
variable (sc : ∀ z : R, ∀ x, D.cl (z • x) = z • D.cl x)

omit [Module R T] in
theorem Ready.split_iff [IsLocalRing R] (r : Ready ⊥ C (j+1) G)
    (a : Modulo (IsLocalRing.maximalIdeal R) e) (h : TermFlat C) (u : Induces e D W f) :
    Split G.out ↔ Function.Surjective f := by
  obtain ⟨_,H,_,_⟩ := r.next
  have := G.finite
  have := H.finite
  exact split_iff_lift.trans (r.onto_iff a h u).symm

omit [Module R T] in
theorem Presents.split_iff [IsLocalRing R] (m : Presents C j ⊥ A B)
    (a : Modulo (IsLocalRing.maximalIdeal R) e) (h : TermFlat C) (u : Induces e D W f) :
    Split B ↔ Function.Surjective f := by
  obtain ⟨_,G,_,rfl,_,r⟩ := m
  exact r.split_iff a h u

include sc in
theorem Presents.exact (m : Presents C j ⊥ A B) (a : Modulo P e) (h : TermFlat C)
    (u : Induces e D W f) (t : Split B) :
    Function.Surjective f ∧ (∀ x, f x = 0 → x ∈ P • (⊤ : Submodule R T)) := by
  refine ⟨(m.onto_iff a h u).mpr ?_, fun x => m.ker_le sc a h u t⟩
  obtain ⟨_,G,_,_,_,r⟩ := m
  obtain ⟨_,H,_,_⟩ := r.next
  have := H.finite
  have := G.finite
  exact t.lift _
end Oka.Grauert.Perfect
