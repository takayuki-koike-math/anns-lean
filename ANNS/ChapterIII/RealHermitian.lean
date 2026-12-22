module

public import ANNS.ChapterIII.RealRotations

/-! # ANNS III.2.154. A smooth compatible metric by gluing in the bundle of bilinear forms -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 220000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
namespace ANNS.ChapterIII.QConvexity.RealModel

open ComplexTangent ComplexGeometry Filter Set Bundle ANNS.OrthogonalSplitting
open scoped ContDiff Manifold Topology
set_option synthInstance.maxHeartbeats 460000
set_option synthInstance.maxSize 65536
set_option backward.defeqAttrib.useBackward true
variable {n : ℕ} {X : Type} [TopologicalSpace X] {A : Atlas X} (d : A.Pure n)

theorem compatible_local (p : X) :
    letI := charted d
    letI := real d
    ∃ U ∈ 𝓝 p, ∃ g : (x : X) → Bilinear (V n) x,
      ContMDiffOn 𝓘(ℝ,R n) (𝓘(ℝ,R n).prod 𝓘(ℝ,Form (R n))) ∞
        (fun x ↦ (⟨x,g x⟩ : TotalSpace (Form (R n)) (Bilinear (V n)))) U ∧
      ∀ x ∈ U, Compatible (g x) := by
  let := charted d
  let := real d
  obtain ⟨f,hf,r⟩ := positive_rotation n
  let L := trivializationAt (Form (R n)) (Bilinear (V n)) p
  let g (x : X) := L.symm x f
  have hh : ∀ x ∈ L.baseSet, matrixAt (R n) g p x = f := by
    intro x hx
    exact congrArg Prod.snd (L.apply_mk_symm hx f)
  refine ⟨L.baseSet,L.open_baseSet.mem_nhds (FiberBundle.mem_baseSet_trivializationAt _ _ p),
    g,?_,?_⟩
  · apply (L.contMDiffOn_section_baseSet_iff (IB:=𝓘(ℝ,R n)) (B:=X) (F:=Form (R n))
      (E:=Bilinear (V n)) (s:=g)).mpr
    exact (contMDiffOn_const (c:=f)).congr (fun x hx ↦ hh x hx)
  intro x hx
  have hb : x ∈ (trivializationAt (R n) (V n) p).baseSet := hx.1
  have hc : x ∈ (coord d p).source := by
    rw [TangentBundle.trivializationAt_baseSet] at hb
    exact hb
  refine ⟨good_of_frame (F:=R n) (p:=p) hb (by rw [hh x hx];exact hf),?_⟩
  let T := (trivializationAt (R n) (V n) p).continuousLinearMapAt ℝ x
  have he (u v : V n x) : f (T u) (T v) = g x u v := by
    rw [← hh x hx,matrixAt_eval g hb]
    simp only [T,(trivializationAt (R n) (V n) p).symmL_continuousLinearMapAt hb]
  have ht (u : V n x) : T (rot n x u) = J n (T u) := frame_rotate d p x hc u
  intro u v
  rw [← he,← he u v,ht,ht,r]

theorem hermitian [T2Space X] [SigmaCompactSpace X] :
    letI := charted d
    letI := real d
    ∃ g : ANNS.OrthogonalSplitting.Metric (R n) (R n) (V n),
      ∀ (x : X) (u v : V n x), g.inner x (rot n x u) (rot n x v) = g.inner x u v := by
  let := charted d
  let := real d
  obtain ⟨s,hs⟩ := exists_contMDiffSection_forall_mem_convex_of_local 𝓘(ℝ,R n)
    (F_fiber:=Form (R n)) (n:=⊤) (Bilinear (V n))
    (fun x ↦ {g : Bilinear (V n) x | Compatible g}) compatible_convex (compatible_local d)
  exact ⟨⟨fun x ↦ s x,fun x ↦ (hs x).1.1,fun x ↦ (hs x).1.2,
    fun x ↦ bundle_unit_bounded (R n) (g:=fun y ↦ s y) (hs x).1,s.contMDiff⟩,
    fun x ↦ (hs x).2⟩

end ANNS.ChapterIII.QConvexity.RealModel
