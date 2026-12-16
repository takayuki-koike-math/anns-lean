module

public import Oka.ClosedSupportOpens

/-! Restriction to a closed subspace computed by the largest ambient open when the sheaf is supported on the subspace. -/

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


def localSections (h : Topology.IsClosedEmbedding f) (L : AbSheaf Y) :
    TopCat.Presheaf AddCommGrpCat.{0} (TopCat.of X) where
  obj V := L.obj.obj (op (wide h V.unop))
  map i := L.obj.map (homOfLE (wide_mono h i.unop.le)).op
  map_id := fun U => L.obj.map_id (op (wide h U.unop))
  map_comp := fun i j => L.obj.map_comp (homOfLE (wide_mono h i.unop.le)).op
    (homOfLE (wide_mono h j.unop.le)).op

theorem wide_cover {I : Type} [Nonempty I] (U : I → Opens X) (y : Y)
    (hy : y ∈ wide h (iSup U)) : ∃ i, y ∈ wide h (U i) := by
  by_cases e : y ∈ range f
  · obtain ⟨x,rfl⟩ := e
    obtain ⟨i,hi⟩ := Opens.mem_iSup.mp ((wide_on h _ _).mp hy)
    exact ⟨i,(wide_on h _ _).mpr hi⟩
  exact ⟨Classical.arbitrary I,(wide_mem h _ _).mpr fun x hx => False.elim (e ⟨x,hx⟩)⟩

theorem local_glue (hs : Supported f L) {I : Type} (U : I → Opens X)
    (s : ∀ i, ASec L (wide h (U i)))
    (he : ∀ i j, rr L (wide_mono h (inf_le_left (a := U i) (b := U j))) (s i) =
      rr L (wide_mono h inf_le_right) (s j)) :
    ∃! t : ASec L (wide h (iSup U)), ∀ i, rr L (wide_mono h (le_iSup U i)) t = s i := by
  cases isEmpty_or_nonempty I with
  | inl hi =>
    have hz (x : X) : f x ∉ wide h (iSup U) := by
      rw [wide_on]
      intro hx
      obtain ⟨i,_⟩ := Opens.mem_iSup.mp hx
      exact isEmptyElim i
    exact ⟨0,fun i => isEmptyElim i,fun t _ => hs _ hz t⟩
  | inr hi =>
    let j (i : I) := wide_mono h (le_iSup U i)
    have hh (i k : I) (W : Opens Y) (a : W ≤ wide h (U i)) (b : W ≤ wide h (U k)) :
        rr L a (s i) = rr L b (s k) := by
      have l : W ≤ wide h (U i ⊓ U k) := by rw [wide_inf]; exact le_inf a b
      have e := congrArg (rr L l) (he i k)
      rwa [rr_rr,rr_rr] at e
    obtain ⟨t,ht⟩ := rr_glue L _ j (wide_cover h U) s hh
    exact ⟨t,ht,fun v hv => rr_eq L _ j (wide_cover h U) v t (fun i => (hv i).trans (ht i).symm)⟩

def restrict (h : Topology.IsClosedEmbedding f) (L : AbSheaf Y) (hs : Supported f L) :
    AbSheaf X where
  obj := localSections h L
  property := by
    apply (TopCat.Presheaf.isSheaf_iff_isSheafUniqueGluing _).mpr
    intro I U s he
    exact local_glue h hs U s he

end Oka.Grauert.ClosedSupport
