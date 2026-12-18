module

public import ANNS.ChapterIII.NormalCrossings
public import ANNS.ChapterIII.EmbeddingEquations
public import ANNS.ChapterIII.ChartEmbedding

/-! # ANNS III.2.69. Adapted coordinates for a single smooth branch and passage through open embeddings. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
namespace ANNS.ChapterIII.ComplexGeometry

open AlgebraicGeometry ANNS.ChapterII ANNS.ChapterII.Ringed ComplexTangent Filter Set
open scoped Topology Manifold ContDiff Classical
open Coherence ANNS.ChapterII.SheafModules

variable {R T : LocRingSpC} {x : R.space} {U V W : Opens R.space} {n m k : ℕ}

namespace AnalyticGeometry

open QuotientCoherence (germAt germAt_res)

variable {A B : Set R.space} {D : Opens (H n)}

open LocalCoordinates

namespace Crossings

open Dimension LocalEquation Along
open scoped ENat nonZeroDivisors

theorem NormalAt.open_image (i : R ⟶ T) [LocallyRingedSpace.IsOpenImmersion i.val]
    {E : Set T.space} (h : NormalAt R (i.val.base ⁻¹' E) x) :
    NormalAt T E (i.val.base x) := by
  obtain ⟨a,s,hs,ha⟩ := h
  exact ⟨⟨a.dim,a.V,a.i ≫ i,
    inferInstanceAs (LocallyRingedSpace.IsOpenImmersion (a.i.val ≫ i.val)),a.center,congrArg i.val.base a.atCenter⟩,s,hs,ha⟩

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {L : Atlas X} {M : Atlas Y} {S : Set X} {p : S} {F : X → Y}

open Atlas ChartModel

theorem of_frame (a : Slice.Frame L p m 1) : NormalAt L.object S p.val := by
  let b : Chart X := ⟨m+1,a.e⟩
  let z : target b := ⟨a.e p.val,a.e.map_source a.mem⟩
  let j := Fin.natAdd m (0 : Fin 1)
  refine ⟨⟨m+1,target b,morphism (param_regular a.admitted),param_open a.admitted,z,
    a.e.left_inv a.mem⟩,{j},Finset.singleton_nonempty _,?_⟩
  apply Eventually.of_forall
  intro q
  change a.e.symm q.val ∈ S ↔ ∃ i ∈ ({j} : Finset (Fin (m+1))), q.val i = a.e p.val i
  rw [a.locus _ (a.e.map_target q.property),a.e.right_inv q.property,a.zero]
  simp only [Finset.mem_singleton,exists_eq_left,funext_iff,Fin.forall_fin_one]
  rfl

theorem of_embedding (h : L.Embedding M F) (z : X) (hd : M.dim (F z) = L.dim z + 1) :
    NormalAt M.object (Set.range F) (F z) := by
  obtain ⟨r,hr,he⟩ := h.equations_at z
  obtain rfl : r = 1 := by omega
  obtain ⟨_,_,⟨a⟩⟩ := he.frame
  exact of_frame a

end Crossings

end AnalyticGeometry

end ANNS.ChapterIII.ComplexGeometry
