module

public import Oka.FiniteCohomology

/-! Largest ambient opens of a closed subspace, and support of a sheaf of abelian groups. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.ClosedSupport
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Cartan Transfer
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {F G : AbSheaf X} {f : TopCat.of X ⟶ TopCat.of Y}
variable {L N : AbSheaf Y} {U V W : Opens Y} {D P Q : Opens X}
variable (h : Topology.IsClosedEmbedding f)


/-- Largest open in the target whose inverse image lies in D. -/
def wide (h : Topology.IsClosedEmbedding f) (D : Opens X) : Opens Y :=
  ⟨(f '' (D : Set X)ᶜ)ᶜ,(h.isClosedMap _ D.isOpen.isClosed_compl).isOpen_compl⟩

theorem wide_mem (D : Opens X) (y : Y) :
    y ∈ wide h D ↔ ∀ x, f x = y → x ∈ D :=
  ⟨fun hy x e => by_contradiction fun hn => hy ⟨x,hn,e⟩,
    fun he ⟨x,hx,e⟩ => hx (he x e)⟩

theorem wide_on (D : Opens X) (x : X) : f x ∈ wide h D ↔ x ∈ D :=
  ⟨fun e => (wide_mem h D _).mp e x rfl,
    fun e => (wide_mem h D _).mpr fun _ hz => h.injective hz ▸ e⟩

theorem wide_mono (i : D ≤ P) : wide h D ≤ wide h P :=
  fun _ hy => (wide_mem h _ _).mpr fun x hx => i ((wide_mem h _ _).mp hy x hx)

theorem pre_wide (D : Opens X) : pre f (wide h D) = D :=
  SetLike.ext fun x => wide_on h D x

theorem le_wide (U : Opens Y) : U ≤ wide h (pre f U) :=
  fun _ hy => (wide_mem h _ _).mpr fun x hx => show f x ∈ U from hx ▸ hy

theorem wide_inf (D P : Opens X) : wide h (D ⊓ P) = wide h D ⊓ wide h P := by
  refine SetLike.ext fun y => ?_
  change y ∈ wide h (D ⊓ P) ↔ y ∈ wide h D ∧ y ∈ wide h P
  rw [wide_mem,wide_mem,wide_mem]
  exact ⟨fun e => ⟨fun x hx => (e x hx).1,fun x hx => (e x hx).2⟩,
    fun e x hx => ⟨e.1 x hx,e.2 x hx⟩⟩

def Supported (f : TopCat.of X ⟶ TopCat.of Y) (L : AbSheaf Y) : Prop :=
  ∀ W : Opens Y, (∀ x, f x ∉ W) → ∀ t : ASec L W, t = 0

include h in
theorem finite : FiniteOver f := by
  refine ⟨fun y => Set.Subsingleton.finite ?_,?_⟩
  · intro x hx z hz
    exact h.injective ((show f x = y from hx).trans (show f z = y from hz).symm)
  intro y D hd
  exact ⟨wide h D,(wide_mem h _ _).mpr (fun x hx => hd ⟨x,hx⟩),(pre_wide h D).le⟩

end Oka.Grauert.ClosedSupport
