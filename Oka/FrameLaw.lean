module

public import Oka.FrameCohomology

/-! The fibre rank identity is invariant under changes of the presentation of the local ring. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Perfect
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
variable {R S k : Type} [CommRing R] [CommRing S] [Field k]
variable {ε : R →+* k} {C : Cochains R} {n t : ℕ}

def RankLaw (ε : R →+* k) (C : Cochains R) (n t : ℕ) : Prop :=
  ∀ {I J K : Type} [Fintype J] {A : (I → R) →ₗ[R] (J → R)}
    {B : (J → R) →ₗ[R] (K → R)} {a : (I → k) →ₗ[k] (J → k)}
    {b : (J → k) →ₗ[k] (K → k)}, Presents C n ⊥ A B → Evaluates ε A a →
    Evaluates ε B b →
      t + Module.finrank k a.range + Module.finrank k b.range = Fintype.card J

theorem Reduces.rankLaw {T : Type} [AddCommGroup T] [Module k T]
    {c : k →+* R} (h : ε.comp c = RingHom.id k)
    {E : Cochains R} (r : Reduces C ⊥ E (RingHom.ker ε)) (D : Classes E n c T) :
    RankLaw ε C n (Module.finrank k T) :=
  fun s w u => dimension h (s.transfer r) w u D

variable {φ : R ≃+* S} {δ : S →+* k}

theorem Evaluates.transport_to (h : δ.comp φ.toRingHom = ε)
    {I J : Type} {A : (I → R) →ₗ[R] (J → R)} {a : (I → k) →ₗ[k] (J → k)}
    (u : Evaluates ε A a) : Evaluates δ (transport φ A) a := by
  have e {L : Type} (v : L → R) : sendRow δ (sendRow φ.toRingHom v) = sendRow ε v :=
    funext fun l => DFunLike.congr_fun h _
  intro v
  obtain ⟨w,rfl⟩ := send_onto φ.toRingHom φ.surjective v
  rw [transport_send,e,e,u]

theorem Translation.rankLaw {E : Cochains S} (g : Translation φ C E)
    (h : δ.comp φ.toRingHom = ε) (e : RankLaw δ E n t) :
    RankLaw ε C n t := by
  have w : (⊥ : Ideal S).comap φ.toRingHom = ⊥ := by
    ext x
    exact map_eq_zero_iff φ φ.injective
  intro I J K f A B a b s v u
  exact e (g.presents w s) (v.transport_to h) (u.transport_to h)
end Oka.Grauert.Perfect
