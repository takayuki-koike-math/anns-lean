module

public import Oka.TraceOverSections

/-! Trace a pair of short complexes and the coefficient morphism between them. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.TraceOver
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Cartan ClosedSupport
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable (i : TopCat.of X ⟶ TopCat.of Y) {F F₁ F₂ : AbSheaf Y} {G G₁ G₂ : AbSheaf X}
variable (v : F ⟶ (directAb i).obj G) {U V : Opens Y}
variable {Z : Set X} {W : Set Y} (t : Set.MapsTo i Z W)

variable {C : ShortComplex (AbSheaf Y)} {D : ShortComplex (AbSheaf X)}
variable (a : C ⟶ D.map (directAb i))

def row : C.map (inverseImage (CompactTrace.incl W)) ⟶
    (D.map (inverseImage (CompactTrace.incl Z))).map (directAb (cut i t)) :=
  ShortComplex.homMk (move i a.τ₁ t) (move i a.τ₂ t) (move i a.τ₃ t)
    (natural i a.τ₁ t C.f D.f a.τ₂ a.comm₁₂.symm).symm
    (natural i a.τ₂ t C.g D.g a.τ₃ a.comm₂₃.symm).symm

abbrev map (q : ℕ) :
    (CompactTrace.inv W F).H q →+ (CompactTrace.inv Z G).H q :=
  AbOver.map (cut i t) (move i v t) q

theorem map_natural (q : ℕ) (a : F ⟶ F₁) (b : G ⟶ G₁) (w : F₁ ⟶ (directAb i).obj G₁)
    (e : a ≫ w = v ≫ (directAb i).map b) (x : (CompactTrace.inv W F).H q) :
    map i w t q (Sheaf.H.map (CompactTrace.map W a) q x) =
      Sheaf.H.map (CompactTrace.map Z b) q (map i v t q x) :=
  AbOver.natural (cut i t) (move i v t) q _ _ _ (natural i v t a b w e) x

theorem delta (e : C.ShortExact) (e' : D.ShortExact) (q : ℕ)
    (x : (CompactTrace.inv W C.X₃).H q) :
    map i a.τ₁ t (q+1) (Sheaf.H.δ (CompactTrace.exact e W) q (q+1) rfl x) =
      Sheaf.H.δ (CompactTrace.exact e' Z) q (q+1) rfl (map i a.τ₃ t q x) :=
  AbOver.delta (cut i t) (row i t a) (CompactTrace.exact e W) (CompactTrace.exact e' Z) q x
end Oka.Grauert.TraceOver
