module

public import Oka.CutSystem
public import Oka.CutSingular

/-! Transfer of scalar estimates on a reduced chart to every coherent module by a three-term resolution. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Cut
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Stein Transfer AnalyticSheaf Montel
variable {X : Type} [TopologicalSpace X] {A : Functions X} {M : SheafOfModules.{0} A.R}
variable {U V W L D : Opens X} {I J K : Type} [Fintype I] [Fintype J] [Fintype K]
namespace Charts.System
variable [Context A] (T : System A M)
open Oka.Grauert.Cut.Frame
variable [T2Space X] [LocallyCompactSpace X] [SecondCountableTopology X]


theorem compact_rows (h : Coherent A.R M) {g : I → Sec M U} (hs : Spans M g)
    (H : SteinOpen A V) (P : Place A V) (m : V ≤ U) (j : L ≤ V)
    (hc : IsCompact (closure (L : Set X))) (hi : closure (L : Set X) ⊆ V) :
    CompactMap (T.S V) (T.S L) (rest M j) :=
  ((P.compact j hc hi).pi I).descend (T.cont_row g m) (T.cont_row g (j.trans m))
    (span_solve H h hs m) (fun a => lin_cut g m a j)

variable (F : Frame A M D)

theorem first_pair (h : Coherent A.R M) (H : SteinOpen A L) (m : L ≤ D) :
    ExactPair ((scalars A L).pi F.J) ((scalars A L).pi F.I) (T.S L) (F.q m) (F.r m) :=
  ⟨cont_mat F.t (F.j m),
    lin_mat F.t (F.j m),
    T.cont_row F.g (F.z m),
    T.lin_row F.g (F.z m),
    comp_zero F.first (F.j m),F.exact_one h H m⟩

theorem second_pair (h : Coherent A.R (SheafOfModules.unit A.R)) (H : SteinOpen A L) (m : L ≤ D) :
    ExactPair ((scalars A L).pi F.K) ((scalars A L).pi F.J) ((scalars A L).pi F.I) (F.f m) (F.q m) :=
  ⟨cont_mat F.b (m.trans F.l),
    lin_mat F.b (m.trans F.l),
    cont_mat F.t (F.j m),
    lin_mat F.t (F.j m),
    comp_zero F.second (m.trans F.l),F.exact_two h H m⟩

include F in
theorem module_graph (ha : Coherent A.R (SheafOfModules.unit A.R)) (h : Coherent A.R M)
    {d : ℕ} (dim : EmbeddingDimensionLE (onOpen A U) d) (H : SteinOpen A U) (H' : SteinOpen A L)
    (m : U ≤ D) {k : L ≤ U} {s : Coeff A.R U} (e : OpenCut A s k) :
    Graph (T.S U) (T.S L) (termAxis M s k) := by
  obtain ⟨R⟩ := slice H dim e
  obtain ⟨gr,tot⟩ := R.exactness
  exact graph_cokernel (gr.pi F.K) (gr.pi F.J) (gr.pi F.I) (tot.pi _) (tot.pi _)
    (second_pair F ha H m) (second_pair F ha H' (k.trans m))
    (T.first_pair F h H m) (T.first_pair F h H' (k.trans m))
    (combine_compatible (rowSections (A := A) F.b) (m.trans F.l) k s)
    (combine_compatible (rowSections (A := A) F.t) (F.j m) k s)
    (combine_compatible F.g (F.z m) k s)
    (F.surj h H m) (F.surj h H' (k.trans m))

end Charts.System

end Oka.Grauert.Cut
