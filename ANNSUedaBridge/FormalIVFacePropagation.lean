module

public import ANNSUedaBridge.FormalIVRelativeConstancy
public import ANNS.ChapterIII.SharedSimplices

/-! # ANNS IV.2.14. A neighbourhood independent of the locus of nonzero germs -/

@[expose] public section
noncomputable section
open Function Set
open scoped Classical
namespace ANNS.ChapterIV.SteinLimit
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 240000
set_option maxRecDepth 5200

open Filter Topology
namespace Along
variable {X : Type} [TopologicalSpace X] {x y : X}
variable {D G K B : Set X}

open ANNS.SimplicialStars ANNS.ChapterIII.Triangulations
open CWBridge FiniteLift
variable {ι : Type} {T : Triangulation X ι} {s t : Finset ι}
variable [T2Space X]

theorem closure_stratum (T : Triangulation X ι) (e : y ∈ closure B) :
    ∃ s ∈ T.complex.faces, y ∈ closure (stratum T s ∩ B) := by
  let A (i : Faces T.complex) := closure (stratum T i.2.val ∩ B)
  have l : LocallyFinite A := by
    refine (locally_finite T).subset fun i => ?_
    rw [← stratum_closure i.2.property.1]
    exact closure_mono inter_subset_left
  have u : B ⊆ ⋃ i, A i := by
    intro z hz
    obtain ⟨t,ht,zt⟩ := exists_face (T.homeomorph z).property
    exact mem_iUnion.mpr ⟨index t ht,subset_closure ⟨zt,hz⟩⟩
  obtain ⟨i,hi⟩ := mem_iUnion.mp (closure_minimal u (l.isClosed_iUnion fun _ => isClosed_closure) e)
  exact ⟨_,i.2.property.1,hi⟩

theorem incident (T : Triangulation X ι) (x : X) :
    ∀ᶠ y in 𝓝 x, ∀ s ∈ T.complex.faces, y ∈ patch T s → x ∈ patch T s := by
  let A (i : Faces T.complex) := if x ∈ patch T i.2.val then ∅ else patch T i.2.val
  have l : LocallyFinite A := by
    refine (locally_finite T).subset fun i => ?_
    unfold A
    split
    · exact empty_subset _
    · exact Subset.rfl
  have c : IsClosed (⋃ i, A i) := by
    apply l.isClosed_iUnion
    intro i
    unfold A
    split
    · exact isClosed_empty
    · rw [← stratum_closure i.2.property.1]
      exact isClosed_closure
  have gx : x ∉ ⋃ i, A i := by
    intro h
    obtain ⟨i,hi⟩ := mem_iUnion.mp h
    by_cases b : x ∈ patch T i.2.val <;> simp [A,b] at hi
  filter_upwards [c.isOpen_compl.mem_nhds gx] with y hy
  intro s hs h
  by_contra b
  apply hy
  refine mem_iUnion.mpr ⟨index s hs,?_⟩
  change y ∈ (if x ∈ patch T s then (∅ : Set X) else patch T s)
  rwa [ite_eq_right b]

/-- The preconnected closed face through y lies in K and meets x. Each
regular open simplex incident at y can be followed along that whole face. -/
theorem along_face (k : OnFaces T K)
    (g : ∀ {p q}, Shared T p q → p ∈ G → q ∈ G)
    (d : ∀ p ∈ K, ∀ᶠ z in 𝓝 p, z ∈ G → Stable G B z)
    (hy : y ∈ K) (ht : t ∈ T.complex.faces) (yt : y ∈ stratum T t)
    (xt : x ∈ patch T t) (e : y ∈ closure (G ∩ B)) :
    x ∈ closure (G ∩ B) := by
  obtain ⟨s,hs,a⟩ := closure_stratum T e
  obtain ⟨z,_,zs,zg,_⟩ := near_closure a univ_mem
  have sg : stratum T s ⊆ G := fun _ h => g ⟨s,zs,h⟩ zg
  have yz : y ∈ patch T s := by
    rw [← stratum_closure hs]
    exact closure_mono inter_subset_left a
  have sub : patch T t ⊆ patch T s := fun _ v => closedFace_mono (Carried.mono yt yz) v
  have kt : patch T t ⊆ K := by
    rw [← stratum_closure ht]
    exact closure_minimal (fun _ b => k.shared ⟨t,yt,b⟩ hy) k.closed
  have conn : IsPreconnected (patch T t) := by
    rw [← stratum_closure ht]
    exact (stratum_preconnected ht).closure
  have l (p) (hp : p ∈ patch T t) : Stable (patch T t) (closure (stratum T s ∩ B)) p := by
    have r : p ∈ closure (stratum T s) := by rw [stratum_closure hs]; exact sub hp
    apply (close_piece sg (stratum_basis hs p r) (d p (kt hp))).restrict
    rwa [stratum_closure hs]
  have m : y ∈ closure (stratum T s ∩ B) :=
    closure_mono (show stratum T s ∩ (G ∩ B) ⊆ stratum T s ∩ B from
      fun _ h => ⟨h.1,h.2.2⟩) a
  exact closure_mono (show stratum T s ∩ B ⊆ G ∩ B from fun _ h => ⟨sg h.1,h.2⟩) (constant conn l yt.1 xt m)

theorem along (k : OnFaces T K)
    (g : ∀ {p q}, Shared T p q → p ∈ G → q ∈ G) (x : X) :
    ∀ᶠ y in 𝓝 x, y ∈ K → ∀ B : Set X,
      (∀ p ∈ K, ∀ᶠ z in 𝓝 p, z ∈ G → Stable G B z) →
      y ∈ closure (G ∩ B) → x ∈ closure (G ∩ B) := by
  filter_upwards [incident T x] with y h
  intro hy B e
  obtain ⟨s,hs,ys⟩ := exists_face (T.homeomorph y).property
  exact along_face k g e hy hs ys (h s hs ys.1)

end Along

end ANNS.ChapterIV.SteinLimit
