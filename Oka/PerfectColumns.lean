module

public import Oka.PerfectRank

/-! Free maps indexed by columns. Evaluation and changes of the local ring act entrywise. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Perfect
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
variable {R k : Type} [CommRing R] [Field k] {I J K : Type}
variable {c : k →+* R} {ε : R →+* k}

variable {N : Type} [AddCommGroup N] [Module R N]

def columns [Fintype I] (v : I → N) : (I → R) →ₗ[R] N where
  toFun x := ∑ i, x i • v i
  map_add' x y := by simp only [Pi.add_apply,add_smul,Finset.sum_add_distrib]
  map_smul' z x := by simp only [Pi.smul_apply,smul_eq_mul,mul_smul,
    Finset.smul_sum,RingHom.id_apply]

theorem columns_apply [Fintype I] (v : I → N) (x : I → R) :
    columns v x = ∑ i, x i • v i := rfl

theorem columns_range [Fintype I] (v : I → N) :
    LinearMap.range (columns (R := R) v) = Submodule.span R (Set.range v) := by
  ext x
  rw [Submodule.mem_span_range_iff_exists_fun]
  rfl

theorem columns_row [Fintype I] (v : I → J → R) (x : I → R) (j : J) :
    columns v x j = ∑ i, x i * v i j := by
  rw [columns_apply,Finset.sum_apply]
  rfl

theorem send_columns [Fintype I] {S : Type} [CommRing S] (φ : R →+* S)
    (v : I → J → R) (x : I → R) :
    sendRow φ (columns v x) = columns (fun i => sendRow φ (v i)) (sendRow φ x) := by
  funext j
  simp only [sendRow,columns_row,map_sum,map_mul]

theorem columns_evaluate [Fintype I] {v : I → J → R} {w : I → J → k}
    (e : ∀ i, sendRow ε (v i) = w i) :
    Evaluates ε (columns v) (columns w) := by
  intro x
  rw [send_columns,funext e]

theorem columns_transport [Fintype I] {S : Type} [CommRing S] (φ : R ≃+* S)
    (v : I → J → R) :
    transport φ (columns v) = columns (fun i => sendRow φ.toRingHom (v i)) := by
  apply LinearMap.ext
  intro x
  obtain ⟨a,rfl⟩ := send_onto φ.toRingHom φ.surjective x
  rw [transport_send,send_columns]

theorem rank [Fintype I] [Fintype J] (v : Matrix J I k) :
    Module.finrank k (columns (R := k) v.col).range = v.rank := by
  rw [columns_range,Matrix.finrank_span_range_col]
end Oka.Grauert.Perfect
