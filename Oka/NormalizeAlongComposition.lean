module

public import Oka.NormalizeStalkInjection
public import Oka.SteinFactorization

/-! Composition on actual stalks with independently specified points in the fibres. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Normalize
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf Cartan Second FiniteMap
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {A : Functions X} {B : Functions Y}
variable {p x y : X} {U D : Opens X} {f g : X → ℂ}
variable {r s : Y → ℂ}
variable {j : TopCat.of Y ⟶ TopCat.of X} {q : Y}
variable {u : Grauert.Map B A j}
variable {T : Type} [TopologicalSpace T] {C : Functions T}
variable {l : TopCat.of Y ⟶ TopCat.of T} {k : TopCat.of T ⟶ TopCat.of X}
variable {v : Grauert.Map B C l} {w : Grauert.Map C A k} {z : T}

theorem along_comp (u : Grauert.Map B A j) (v : Grauert.Map B C l) (w : Grauert.Map C A k)
    (e : l ≫ k = j) (y : Fiber j p) (x : Fiber k p) (i : l y.val = x.val) :
    TraceTensor.alongHom u.ringMap p y =
      (TraceTensor.alongHom v.ringMap x.val ⟨y.val,i⟩).comp
        (TraceTensor.alongHom w.ringMap p x) := by
  subst j
  rw [SteinFactor.map_unique u (v.comp w)]
  apply RingHom.ext
  intro b
  obtain ⟨U,_,hp,s,rfl⟩ := StalkRing.repr b (show p ∈ (⊤ : Opens X) from trivial)
  rw [RingHom.comp_apply,TraceTensor.along_germ,TraceTensor.along_germ,TraceTensor.along_germ]
  rfl

theorem along_kernel (g : IsModification v) (u : Grauert.Map B A j) (w : Grauert.Map C A k)
    (e : l ≫ k = j) (y : Fiber j p) (x : Fiber k p) (i : l y.val = x.val)
    (d : IsDomain (baseStalk C x.val)) :
    RingHom.ker (TraceTensor.alongHom u.ringMap p y) =
      RingHom.ker (TraceTensor.alongHom w.ringMap p x) := by
  rw [along_comp u v w e y x i]
  ext b
  rw [RingHom.mem_ker,RingHom.comp_apply,map_eq_zero_iff _ (g.stalk_injective d _),
    RingHom.mem_ker]
end Oka.Grauert.Normalize
