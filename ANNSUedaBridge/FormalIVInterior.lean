module

public import ANNSUedaBridge.FormalIVFormalSections
public import ANNSUedaBridge.FormalIVCompactModel

/-! # ANNS IV.2.14. Restriction between a compact set and open sets -/

@[expose] public section
noncomputable section
open Function Set
open scoped Classical
namespace ANNS.ChapterIV.SteinLimit
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 240000
set_option maxRecDepth 5200

open CategoryTheory Opposite AlgebraicGeometry TopologicalSpace Filter Topology
open ANNS.ChapterII Ringed ANNS.ChapterIII ComplexGeometry AnalyticGeometry
open Coherence QuotientCoherence
open ANNS.ChapterIV.JetTopology
open FormalPrinciple.Change

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option Elab.async false

namespace Compact
variable {R : LocRingSpC} {K L M : Set R.space} {U V : Opens R.space} {x : R.space}
open Intrinsic

def insideOpen (K : Set R.space) : Opens R.space := ⟨interior K,isOpen_interior⟩

def toCompact (i : K ⊆ (U : Set R.space)) : Ringed.Sections R.space U →+* B R K :=
  Model.fromOpen (ideal R) (fun p => i p.val.property)

theorem eval_toCompact (i : K ⊆ (U : Set R.space)) (hx : x ∈ K)
    (s : Ringed.Sections R.space U) :
    eval x hx (toCompact i s) = Tower.of _ (germAt R (i hx) s) := rfl

def toOpen (h : IsFormal R) (i : (U : Set R.space) ⊆ K) :
    B R K →+* Ringed.Sections R.space U :=
  (openEquiv h U).symm.toRingHom.comp (onPart (fun p => i p.property))

theorem open_image (h : IsFormal R) (i : (U : Set R.space) ⊆ K) (s : B R K) :
    openEquiv h U (toOpen h i s) =
      onPart (C := (ideal R).support) (W := Model.onCenter _ U) (fun p => i p.property) s :=
  (openEquiv h U).apply_symm_apply _

theorem open_cut (h : IsFormal R) (i : (U : Set R.space) ⊆ K) (j : K ⊆ L) (s : B R L) :
    toOpen h i (cut j s) = toOpen h (i.trans j) s := by
  apply (openEquiv h U).injective
  rw [open_image,open_image]
  rfl

theorem open_smaller (h : IsFormal R) (i : (U : Set R.space) ⊆ K)
    (j : V ≤ U) (s : B R K) :
    R.space.presheaf.map (homOfLE j).op (toOpen h i s) = toOpen h (U := V) (Set.Subset.trans j i) s := by
  apply (openEquiv h V).injective
  rw [openEquiv_res,open_image,open_image]
  rfl

theorem toCompact_toOpen (h : IsFormal R) (i : (U : Set R.space) ⊆ K)
    (j : L ⊆ (U : Set R.space)) (s : B R K) :
    toCompact j (toOpen h i s) = cut (j.trans i) s := by
  refine ext fun y hy => ?_
  let p : (ideal R).base := ⟨y,(support R).ge (mem_univ _)⟩
  let u : Model.onCenter (ideal R).support U := ⟨p,j hy⟩
  exact congrArg (fun t => t.val u) (open_image h i s)

theorem toOpen_toCompact (h : IsFormal R) (i : K ⊆ (U : Set R.space))
    (j : (V : Set R.space) ⊆ K) (s : Ringed.Sections R.space U) :
    toOpen h j (toCompact i s) =
      R.space.presheaf.map (homOfLE (show V ≤ U from j.trans i)).op s := by
  apply (openEquiv h V).injective
  rw [openEquiv_res,open_image]
  rfl

/-- Germ on the interior of K, using the intrinsic isomorphism on the interior. -/
def atPoint (h : IsFormal R) (hx : x ∈ interior K) : B R K →+* LocalRing R x :=
  (germAt R (U := insideOpen K) hx).comp (toOpen h (U := insideOpen K) interior_subset)

theorem atPoint_open (h : IsFormal R) (hx : x ∈ interior K)
    (i : K ⊆ (U : Set R.space)) (s : Ringed.Sections R.space U) :
    atPoint h hx (toCompact i s) = germAt R (i (interior_subset hx)) s := by
  rw [atPoint,RingHom.comp_apply,toOpen_toCompact,germAt_res]

theorem atPoint_cut (h : IsFormal R) (hx : x ∈ interior K)
    (i : K ⊆ L) (s : B R L) :
    atPoint h hx (cut i s) = atPoint h (interior_mono i hx) s := by
  let j : insideOpen K ≤ insideOpen L := interior_mono i
  rw [atPoint,atPoint,RingHom.comp_apply,RingHom.comp_apply,open_cut]
  rw [← open_smaller h (U := insideOpen L) (K := L) interior_subset j,germAt_res]

end Compact

end ANNS.ChapterIV.SteinLimit
