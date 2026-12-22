module

public import ANNSUedaBridge.FormalIVNeighbour

/-! # ANNS IV.2.14. Common representatives for finite tuples and their equations -/

@[expose] public section
noncomputable section
open Function Set
open scoped Classical
namespace ANNS.ChapterIV.SteinLimit
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 240000
set_option maxRecDepth 5200

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option Elab.async false

open CategoryTheory Opposite AlgebraicGeometry TopologicalSpace Filter Topology
open ANNS.ChapterII Ringed ANNS.ChapterIII ComplexGeometry
open Coherence QuotientCoherence

namespace Near
variable {R : LocRingSpC} {K L M : Set R.space} {U V W : Opens R.space} {x : R.space}

variable {ι : Type*} [Finite ι]

theorem commonOpen (D : ι → Opens R.space)
    (inc : ∀ i, K ⊆ (D i : Set R.space)) :
    ∃ U : Opens R.space, K ⊆ (U : Set R.space) ∧ ∀ i, U ≤ D i := by
  let U : Opens R.space := ⟨⋂ i, (D i : Set R.space),isOpen_iInter_of_finite fun i => (D i).isOpen⟩
  exact ⟨U,fun _ h => mem_iInter.mpr (fun i => inc i h),fun i _ hy => mem_iInter.mp hy i⟩

theorem tuple_on (s : ι → Sec R K) (h : K ⊆ (V : Set R.space)) :
    ∃ (U : Opens R.space) (j : K ⊆ (U : Set R.space)) (_ : U ≤ V)
      (a : ι → Ringed.Sections R.space U), ofOpen j ∘ a = s := by
  choose D i t ht using fun l => rep (s l)
  obtain ⟨W,w,u⟩ := commonOpen D i
  have k : K ⊆ (W ⊓ V : Opens R.space) := fun _ hy => ⟨w hy,h hy⟩
  let e (l : ι) : W ⊓ V ≤ D l := inf_le_left.trans (u l)
  refine ⟨W ⊓ V,k,inf_le_right,fun l => R.space.presheaf.map (homOfLE (e l)).op (t l),?_⟩
  exact funext fun l => (restrict_res k (e l) (t l)).trans (ht l)

theorem tuple (s : ι → Sec R K) :
    ∃ (U : Opens R.space) (j : K ⊆ (U : Set R.space))
      (a : ι → Ringed.Sections R.space U), ofOpen j ∘ a = s := by
  obtain ⟨U,j,_,a,e⟩ := tuple_on (V := ⊤) s (fun _ _ => trivial)
  exact ⟨U,j,a,e⟩

theorem equations_on (i : K ⊆ (U : Set R.space))
    (a b : ι → Ringed.Sections R.space U) (e : ∀ t, ofOpen i (a t) = ofOpen i (b t)) :
    ∃ (W : Opens R.space) (j : W ≤ U), K ⊆ (W : Set R.space) ∧ ∀ t,
      R.space.presheaf.map (homOfLE j).op (a t) =
      R.space.presheaf.map (homOfLE j).op (b t) := by
  choose D u d g using fun t => shrink_eq i (a t) (b t) (e t)
  obtain ⟨V,v,l⟩ := commonOpen D d
  let j : U ⊓ V ≤ U := inf_le_left
  refine ⟨U ⊓ V,j,fun _ h => ⟨i h,v h⟩,fun t => ?_⟩
  apply TopCat.Presheaf.section_ext R.space.sheaf (U ⊓ V)
  intro y hy
  have h : y ∈ D t := l t hy.2
  exact (germAt_res j hy (a t)).trans (((germAt_res (u t) h (a t)).symm.trans
    ((congrArg (germAt R h) (g t)).trans (germAt_res (u t) h (b t)))).trans
      (germAt_res j hy (b t)).symm)

end Near

end ANNS.ChapterIV.SteinLimit
