module

public import Oka.NormalizeIsoNearFactors
public import Oka.NormalizeModificationLocus

/-! Stability of proper modifications under surjective factorization and composition. -/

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
variable [T2Space X] [LocallyCompactSpace X] [SecondCountableTopology X]
variable [T2Space Y] [LocallyCompactSpace Y] [SecondCountableTopology Y]
variable {T : Type} [TopologicalSpace T] {C : Functions T}
variable {l : TopCat.of Y ⟶ TopCat.of T} {k : TopCat.of T ⟶ TopCat.of X}
variable {v : Grauert.Map B C l} {w : Grauert.Map C A k} {z : T}
variable [T2Space T] [LocallyCompactSpace T] [SecondCountableTopology T]

theorem modification_of_dense_iso (u : Grauert.Map B A j) (a : Atlas A) (b : Atlas B)
    (h : IsProperMap j) (t : Function.Surjective j)
    (d : Dense (j ⁻¹' (isoOpen u : Set X))) : IsModification u :=
  ⟨a,b,h,t,isoOpen u,d,iso_chart a b u h t⟩

theorem IsModification.factors (h : IsModification u) (c : Atlas C)
    (v : Grauert.Map B C l) (w : Grauert.Map C A k) (e : l ≫ k = j)
    (s : Function.Surjective l) : IsModification v ∧ IsModification w := by
  have t : Function.Surjective k := Function.Surjective.of_comp (g := l)
    (show Function.Surjective (l ≫ k) by rw [e]; exact h.onto)
  have d (y : Y) (hy : j y ∈ isoOpen u) :=
    IsoNear.factors h.target h.source c v w (show IsoNear u (j y) from hy) h.proper h.onto e s
  have i (y : Y) : k (l y) = j y := congrArg (fun m => m y) e
  refine ⟨modification_of_dense_iso v c h.source (proper_left e h.proper) s
    (h.dense_preimage_iso.mono fun y hy => (d y hy).2 _ (i y)),
    modification_of_dense_iso w h.target c (proper_right e h.proper s) t ?_⟩
  intro x
  obtain ⟨y,rfl⟩ := s x
  apply mem_closure_iff.mpr
  intro S o a
  obtain ⟨z,hz,b⟩ := h.dense_preimage_iso.inter_open_nonempty _
    (o.preimage l.hom.continuous) ⟨y,a⟩
  exact ⟨l z,hz,show IsoNear w (k (l z)) by rw [i]; exact (d z b).1⟩

theorem IsModification.comp (g : IsModification v) (h : IsModification w) :
    IsModification (v.comp w) := by
  apply modification_of_dense_iso _ h.target g.source (h.proper.comp g.proper) (h.onto.comp g.onto)
  have d := g.dense_preimage_iso.inter_of_isOpen_left (g.dense_preimage h.dense_preimage_iso)
    ((isoOpen v).isOpen.preimage g.proper.continuous)
  apply d.mono
  rintro y ⟨hy,ey⟩
  have i : IsoNear w (k (l y)) := ey
  refine IsoNear.comp h.target g.source g.target v w i ?_ g.proper h.proper g.onto h.onto
  intro x hx
  rw [show x = l y from i.single hx rfl]
  exact hy
end Oka.Grauert.Normalize
