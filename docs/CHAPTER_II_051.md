# Chapter II　Čech 比較から射影極限まで

ANNS v1.2 に対応する v0.51.0 の案内です。§1 の Siegel は別プロジェクトです。
[番号別早見表](CHAPTER_II_LOOKUP.md)に、対応する本文の印刷ページ、演習の Appendix 解答ページと Lean 宣言へのリンクがあります。
§2 以降は 127 項目を収録し、うち 2 項目に未証明の部分があります。[全章の索引](THEOREM_INDEX.md)も参照してください。

## 手元での引用

プロジェクトのルートで以下を実行すると、該当する import と #check をコピーできます。

```sh
python3 scripts/lookup.py II.3.79 --lean
python3 scripts/lookup.py II.3.80 --lean
python3 scripts/lookup.py II.Ex.3 --lean
python3 scripts/lookup.py II.3.112 --lean
```

[引用の全件検査](../Verification/ChapterIICheck.lean)には Chapter II の 880 件を収録しています。
[検証記録](VERIFICATION.md)と[外部入力の台帳](external-inputs.json)を参照できます。

## II.3.79・80 の使い分け

名前空間は `ANNS.ChapterII.OrderedCech.Comparison` です。

| 目的 | 宣言 | 必要な条件 |
| --- | --- | --- |
| 被覆から層コホモロジーへ送る | [`theorem_3_79_i`](../ANNS/ChapterII/CechCanonicalComparison.lean#L47), `comparison_refine`, `kappa_natural` | 任意の開被覆、任意の次数 |
| 被覆を固定して同型を得る | [`theorem_3_79_ii`, `lerayIso`](../ANNS/ChapterII/CechLerayComparison.lean#L68) | 係数層に対して Leray |
| すべての被覆の帰納極限で同型を得る | [`theorem_3_79_iii`, `globalIso`](../ANNS/ChapterII/CechGlobalComparison.lean#L78) | パラコンパクト Hausdorff |
| 1 次で帰納極限を比較する | [`global_degree_one_iso`](../ANNS/ChapterII/CechFirstGlobal.lean#L67) | 任意の空間 |
| 接続射の可換性を示す | [`boundary_compare`](../ANNS/ChapterII/CechDerivedBoundary.lean#L46) | 短完全列の核が Leray |
| 持ち上げから接続射を計算する | [`boundary_lift`](../ANNS/ChapterII/CechDerivedBoundary.lean#L38) | 短完全列と具体的な持ち上げ。非輪状性は不要 |
| 細分後に大域接続射を計算する | [`globalBoundary_compute`](../ANNS/ChapterII/CechGlobalBoundary.lean#L61) | パラコンパクト Hausdorff |

[被覆の比較と細分](../Examples/CechLerayApplications.lean)と[接続射の自然性](../Examples/CechBoundaryTransport.lean)は単独で型検査できる利用例です。
証明では、各点の芽の全族への埋め込みを単射層に対して分裂させ、点ごとに添字を挿入して正次数を縮約します。
単射層への埋め込みの余核で次数をずらし、接続射の計算規則から[比較射の一意性と選択への非依存性](../ANNS/ChapterII/CechComparisonUniqueness.lean#L36)を証明しています。

## 演習と幾何への応用

* **章末問題 II.2**　Appendix pp.883–886 の最初の解法に沿い、正則指数列の導来接続射を正向きのループに評価した値が巻数の負になることを確認しました。生成元の符号と座標関数の大域対数の不存在も含みます。
* **章末問題 II.3**　(v) は Appendix p.889 の (iv) からの帰着を使い、任意次数の Leray 同型で結論を得ます。
* **II.3.81**　重心座標の下限で定めた開集合を使い、単体複体の実現の任意の開部分空間に良い被覆の細分を構成します。開星の有限交叉で局所定数層の高次コホモロジーが消えるので、Leray 性を別に仮定する必要はありません。係数に関する自然性と I.7.24 の同型との一致も確認しました。[三角形分割とモノドロミー](../Examples/TriangulatedComparison.lean)ではこの同型で遷移関数の類をループに評価します。
* **II.3.82–83**　σ コンパクトな有限次元多様体で、スカラーおよび平坦束係数の de Rham、Čech、層コホモロジーを比較します。三角形分割の存在は従来と同じく入力です。一般の滑らかな多様体でその存在を構成する証明は含みません。カレントとの比較には実座標で向き付きアトラスとコンパクト集合による増大列を使います。非自明な平坦束でも、可縮な開集合から可縮な小開集合への平行切断の制限が全単射であることから非輪状性を導きました。II.3.65 の層分解の具体化は経由していません。
* **II.3.84–88**　局所原始関数の差、従属する滑らかな整数係数 1 サイクル上の周期、平坦な遷移関数、指数列と第 1 Chern 類を扱います。[連続の場合の計算](../Examples/ChernRepresentatives.lean)と[滑らかな場合との比較](../Examples/SmoothLineComparison.lean)があります。Mini-Exercise II.3.88 では Appendix の指数列の図式を用います。
* **II.3.94**　複素局所環付き空間の射を切断と茎で合成し、圏の公理を確認しました。Appendix pp.879–880 の解答に対応します。II.3.97 では局所環付き空間の局所モデルから多様体と構造層を復元しました。
* **II.3.100–105**　高次順像、Leray 五項完全列とその細分解による計算、遷移関数からの可逆加群層の構成、テンソル積と Čech H¹ の加法の対応を扱います。II.3.103 では局所階数と剰余体上のファイバー次元の一致を示しました。局所自由層の平坦性は無限階数まで扱います。[可逆層のテンソル積と平坦な引き戻し](../Examples/PicardTensor.lean)も参照してください。
* **II.3.112–118**　有限交叉と台上の局所代表を制御して Čech データを延長し、単射層の制限が非輪状であることを導きます。逆像の完全性を使い、mathlib の Ext 上で標準射を作ります。II.3.112 では有限 Leray 細分条件を使わず、II.3.113 の分離条件で全次数の同型を得ます。II.3.117 では小近傍上での平坦同型を構成します。II.3.118 では開集合の各段階で細分が与える連続線形写像を Ext の制限写像と照合しました。[異なる近傍で与えた類が一致する条件](../Examples/NeighborhoodClasses.lean)の例があります。
* **II.3.119**　塔のコホモロジーと極限の比較です。式 (87) は切断ごとの計算です。(88) は実際の右導来関手を左端に持つ Milnor 短完全列です。下に有界な複体では単射分解への写像が極限後も擬同型になることを証明しました。(89) は Čech 複体と極限の交換です。(90) は仮定 A の下で右端を標準比較射と特定し、仮定 B を加えると同型になります。[射影極限の利用例](../Examples/LimitsOfSheaves.lean)では、仮定の違いを確認できます。

## 出典と依存関係

今回も mathlib は lake-manifest.json のリビジョンに固定しました。既存の移植箇所とライセンスは[再利用記録](CHAPTER_II_REUSE.md)を参照してください。
Čech 比較では [Stacks 01EP](https://stacks.math.columbia.edu/tag/01EP)、コンパクト集合に関しては [09V3](https://stacks.math.columbia.edu/tag/09V3) と [09UW](https://stacks.math.columbia.edu/tag/09UW) を照合先としています。
今回の比較定理はプロジェクト内で証明しました。仮定として使う条件は宣言の型に残しています。新しい数学的公理や外部入力の登録はありません。

<a id="remaining"></a>

## 部分対応と残っている作業

以下は Chapter II の番号付き項目で部分対応としたものです。個々の宣言の型と証明済みの範囲は `python3 scripts/lookup.py II.3.65 --json` などで確認できます。

* **II.3.65**　微分形式とカレントの分解による比較。Instantiate the local resolution data with the actual sheaves of forms and currents in Chapter I, identify their global complexes and connect (86) to I.8.54.
* **II.3.73**　コンパクト台の微分形式とカレントの分解比較。Supply the actual flat forms and currents as the two local resolutions and identify the compactly supported section complexes with those of Chapter I, as in II.3.65.

## 今回の実装範囲

各行はこの版で追加した証明の範囲です。以前の証明を含む通算範囲は番号別早見表から確認できます。

* **II.3.79**　Čech 比較射・Leray の定理・パラコンパクト Hausdorff 空間の比較同型。The horizontal exactness of p.286 in every positive degree for an arbitrary indexed open cover follows by splitting the embedding into all families of germs and contracting the Čech complex pointwise. The Leray condition passes to the cokernel of an injection into an injective sheaf. Dimension shifting with an injective middle sheaf constructs the natural comparison in every degree. This proves all three assertions, including Leray and the comparison over all covers on paracompact Hausdorff spaces. Degree one works globally on every space. The boundary characterization determines the comparison uniquely, independently of all injective embeddings. Naturality in the coefficient sheaf also holds on the colimit.
* **II.3.80**　Čech 接続射と層コホモロジーの接続射の一致。Identify this boundary with the sheaf long exact sequence by the actual comparison maps in all degrees. A chosen lift already suffices for the formula without acyclicity. For paracompact Hausdorff spaces compute the global Čech boundary after one refinement, with no Leray hypothesis.
* **II.3.81**　局所定数層・開星被覆と特異コホモロジー。For any abelian group, identify Čech cohomology of the locally constant sheaf on a good cover with ordinary singular cohomology naturally in coefficients. Open stars give precisely I.7.24. Construct cofinal good covers of open subspaces by barycentric coordinate inequalities. Their intersections are star-shaped. Prove acyclicity on the open stars and all nonempty intersections. Obtain the global and derived-sheaf comparisons in every degree with no further Leray assumption. The maps are natural in coefficients and agree with I.7.24. Include the independent logarithmic computation in degree two. In degree one a good cover suffices without triangulation. The singular comparison is independent of that cover.
* **II.3.82**　de Rham・特異・Čech コホモロジーの比較。Compare de Rham, singular, global Čech and derived sheaf cohomology using a triangulation as in I.7.24. Prove agreement with the original periods and with refinement. Compare with geometric LF currents in every degree for an oriented real coordinate atlas, including independence of the composite from the triangulation.
* **II.3.83**　平坦束の平行切断の層と de Rham 比較。Construct the sheaf of parallel local sections and identify its ordered Čech complex with the flat complex for an adapted good cover of a possibly nontrivial bundle. Compare de Rham and Čech groups in all degrees, then pass to derived and global groups under Leray. Use rigidity on contractible subopens to discharge Leray for adapted covers and for arbitrary triangulations. For a triangulation, no chart subordination is needed. The comparison through global Čech and derived sheaf cohomology agrees in every degree with integration into geometric currents on oriented manifolds in real coordinates. Use vanishing of both groups above the dimension.
* **II.3.84**　局所原始関数と 1 次 Čech 類の符号・周期。Degree-one de Rham and Čech isomorphism on a good cover. Smooth primitives satisfy c(j,k)=f(j)−f(k). Compare both choices of representatives via the weighted primitive and evaluate periods on a finite family of subordinate smooth edges joined by a permutation. Give the partition formula with zero extension. Evaluate the period on arbitrary integral smooth one-cycles whose edges are subordinate to the good cover. The global version uses the native trivial line bundle on the manifold. The period statement here concerns subordinate smooth cycles. The comparison for an arbitrary continuous representative is separate.
* **II.3.85**　平坦束の同型類・一次 Čech 類と逆モノドロミー。Identify the I.7 flat bundle classes with degree-one Čech and sheaf cohomology on path-connected locally path-connected spaces with faithful continuous action. Check changes of trivializations and inverse endpoint monodromy by oriented products. On any space the quotient by locally constant changes of frame is identified with the full first Čech group and every such change gives a flat isomorphism. Compare with singular H¹ on good covers via evaluation on subdivided loops. Identify the character as inverse endpoint transport using I.7.32. The all-basepoint loop criterion does not require connectedness. Evaluate the actual all-degree map of II.3.81 on the class represented by the original transition cocycle.
* **II.3.86**　連続指数完全列・第1 Chern 類と複素直線束の分類。The normalized continuous exponential sequence is short exact. A locally finite partition of unity contracts positive scalar Čech cochains, proving scalar acyclicity. Classify complex line bundles by integral sheaf cohomology in degree two. Show the logarithmic representative after refinement, the tensor product formula and the sign of the dual. For a triangulation, verify agreement with the integral singular Chern class of I.7.37 and prove additivity.
* **II.3.87**　滑らかな指数完全列と位相的な第1 Chern 類との一致。Construct the smooth exponential sequence and the comparison with continuous functions for finite-dimensional Hausdorff σ-compact smooth manifolds. Prove acyclicity, the forgetful isomorphism on positive sheaf cohomology and equality of first Chern classes. Identify smooth changes of frame with equality of classes and give a compatible smooth atlas on the original topological line bundle over the same base.
* **II.3.88**　整数係数から複素係数への単射と平坦複素直線束の位相的自明性。Use the exponential diagram of the Appendix for locally constant and continuous coefficients. Prove injectivity of the integer to complex coefficient homomorphism in degree two on sheaf and singular cohomology. Construct an actual bundle isomorphism to the product for every flat complex line bundle. Finite generation and torsion freeness are needed only for integral H₁.
* **II.3.89**　環付き空間・局所環付き空間。Construct a ringed space from a topological space and a sheaf of commutative rings, and a locally ringed space from locality at each stalk.
* **II.3.90**　構造層の記号と連続・正則関数の例。Use the structure sheaf convention and realize continuous and holomorphic function examples. See II.3.97 for smooth functions.
* **II.3.91**　茎の極大イデアル・剰余体と局所準同型。Residue zero detects membership in the maximal ideal. Both criteria for a local homomorphism agree.
* **II.3.92**　環付き空間の射と局所性。Ringed-space morphisms and their stalkwise local condition.
* **II.3.93**　構造層の射の随伴による表示。The inverse-image description of the structure morphism follows by adjunction.
* **II.3.94**　複素局所環付き空間の圏・射の合成。Define locally ringed spaces over the complex numbers with the specified residue maps. Verify the category laws and compute composition on sections and stalks as in the Appendix, pp.879–880.
* **II.3.95**　剰余体を用いた切断の値と射との両立。Evaluation through the residue field, its compatibility with morphisms and the criterion for vanishing.
* **II.3.96**　複素数体に付随する一点空間と終対象。The spectrum of the complex numbers gives a one-point space with the expected sections and the required terminal property.
* **II.3.97**　滑らかな多様体を局所環付き空間として復元。Construct local rings of smooth function germs, recover smooth maps from morphisms of the associated locally ringed spaces and identify isomorphisms with diffeomorphisms. Reconstruct the smooth atlas from local isomorphisms of complex locally ringed spaces and glue the structure sheaf on the original topological space. Prove the converse for smooth charts.
* **II.3.98**　点への逆像と引き戻しの相違。Compare the inverse image and the pullback at a point of an open subset of the complex plane. Compute global sections and distinguish the resulting rings via holomorphic germs.
* **II.3.99**　逆像の完全性・加群の引き戻しと順像の随伴。Exact inverse image on abelian sheaves, pullback and direct image adjunction on modules over arbitrary ringed spaces, and both one-sided exactness statements (Stacks 0094, 01AJ).
* **II.3.100**　高次順像と逆像開集合上のコホモロジー。Define the higher direct images on all ringed spaces, identify degree zero, compute via any injective resolution and identify the derived sections of the composite over an open with cohomology over its inverse image after restriction of scalars. Identify the higher direct image with the associated sheaf of the cohomology presheaf, computing on all opens by one injective resolution. Derive vanishing locally and identify the value at the terminal complex point with ordinary cohomology.
* **II.3.101**　Leray の五項完全列と4本の射の自然性。All four arrows of the natural Leray five-term sequence. Prove exactness for left exact functors with acyclic images of injectives and a module-valued outer functor. Direct images of flabby modules are flabby. Apply this to modules over any morphism of ringed spaces and to every open. The two source groups are identified by II.3.100.
* **II.3.102**　非輪状分解による五項完全列の計算。Replace an injective embedding by an embedding whose middle object satisfies the three acyclicity conditions. The tail accepts an arbitrary monic comparison, supplied by the next acyclic embedding and dimension shift. For a closed map, the direct image of a fine module sheaf is fine. Local vanishing on the inverse images of opens gives P1 and P2, while fineness gives P3. Compare ambient cohomology naturally with that on the open subspace by restricting an injective resolution. For a closed map, fineness on the open inverse images implies all three conditions. Compute the four arrows with the first two rows of an acyclic resolution and prove agreement with the standard sequence.
* **II.3.103**　局所自由加群・階数と可逆加群。Use mathlib's locally free sheaves on the ringed site (Stacks 01C6), with finite-rank local bases and the rank-one convention. The rank from finite local bases is locally constant for nonzero stalks. Compute the fiber dimension over the residue field with stalk first in the tensor product, using local module bases. The classification by transition data in II.3.104 is for rank one.
* **II.3.104**　単元の層と可逆加群の貼り合わせ。Use the actual sheaf of units. Identify the quotient of rank-one transition cocycles by changes on a common refinement with Čech H¹, including tensor product and dual. Construct the module sheaf of compatible tuples and recover the original transition data. Classify isomorphism classes of all invertible modules by Čech H¹ and verify the group law against the sheafified tensor product. Identify the unit, inverse class and cancellation isomorphisms.
* **II.3.105**　テンソル積の層化と平坦加群。Define tensor product by sheafification, flatness by exactness, and prove flatness of the tensor unit. Tensoring by an invertible module is an equivalence. Tensoring by any module preserves epimorphisms. Finite locally free sheaves are flat with no uniform bound on rank. Prove flatness for arbitrary locally free sheaves, including infinite rank, by truncating to finite support locally.
* **II.3.106**　加群の平坦性と平坦束の用語。Flatness here concerns exactness of tensoring with a module. For locally constant transition functions see II.3.85.
* **II.3.107**　平坦性の下での引き戻しの完全性。Express the source structure sheaf as a module over the inverse image ring and deduce exactness of pullback from flatness and the specified comparison isomorphisms. Construct the inverse image of modules using left Kan extension and sheafification. The adjunction for extension of scalars supplies both comparison isomorphisms. Only the flatness hypothesis is needed for exactness.
* **II.3.108**　連続・滑らかな複素ベクトル束の商写像の分裂。Split surjective bundle maps continuously and smoothly, with a genuine right inverse and complementary subbundle in each case. For the sheaf argument prove surjectivity via H¹ and give a splitting criterion under the Hom-sheaf identifications. The two geometric statements do not require the Hom-sheaf hypotheses.
* **II.3.109**　平面領域とスキームの違い・大域切断環の非ネーター性。A nonempty plane open with its holomorphic sheaf is not isomorphic to a scheme, already by the absence of nonempty compact opens. Its ring of global sections is non-Noetherian by I.Ex.7.
* **II.3.110**　点での逆像とファイバー・正則関数の芽の剰余写像。For a point of a plane domain identify the inverse image with the ring of holomorphic germs. The residue evaluation has nonzero kernel, and quotienting recovers the point ring.
* **II.3.111**　コンパクト集合に沿う有限 Leray 細分の共終条件。Use the union of each finite family as its neighborhood and the actual inverse image for the restricted sheaf.
* **II.3.112**　コンパクト集合の近傍上のコホモロジーの帰納極限。In degree zero sections along the compact set extend to a neighborhood and equality holds after shrinking. In positive degrees the restriction of an injective is acyclic by II.3.115 and the paracompact comparison in II.3.79. Construct the canonical map by the exact inverse image on Ext and the tautological section of the free abelian sheaf on an open. Prove the isomorphism by dimension shifting and the universal property of the actual filtered colimit. No finite Leray refinement hypothesis is necessary. Two cohomology classes on different opens have equal germs exactly when they become equal after restriction to a smaller common neighborhood.
* **II.3.113**　有限 Leray 条件を外した近傍比較・部分集合上の分離条件。Prove the comparison under the weaker Stacks 09V3 hypotheses by shrinking with closure control only along the compact set. Distinct points of the compact subset only have to admit disjoint ambient neighborhoods.
* **II.3.115**　有限 Čech データの近傍への延長と縮小による消滅。Extend cochains on a compact subspace to finite families on a neighborhood with control of a prescribed refinement. Shrink to kill cochains zero on the trace, preserve cocycles and obtain representatives of all global Čech classes.
* **II.3.116**　有限被覆の多重共通部分を同時に制御する細分。Finite refinement with simultaneous control of all ordered intersections and their closures.
* **II.3.117**　平坦直線束の近傍への延長と縮小後の一意性。For a compact subspace of a T3 space extend locally constant transition data to a finite atlas on a neighborhood, and obtain a gauge after common shrinking. Prove existence and uniqueness up to flat isomorphism for the actual total spaces, including unitary and complex groups. Also give the alternative argument on a given deformation retract neighborhood.
* **II.3.118**　可算な共終 Leray 被覆列とコンパクトな閉包。Construct nested cofinal finite Leray coverings with compact closures subordinate to the preceding terms from a countable basis. In particular this applies on a locally compact metrizable space. Construct a cover-cofinal sequence. Give its complex Čech quotients the locally convex quotient topology, identify their direct limit with the actual cohomology on the compact set and transport the locally convex final topology and the conditional strict countable LF presentation. It suffices that one open neighborhood be locally compact and metrizable. Compute closures there, or in X when X is Hausdorff. With fixed section topologies the cover-cofinal choices give canonically homeomorphic limits. The stage maps use refinement through Leray. Prove that the maps on paracompact Hausdorff open stages agree with the ambient Ext restrictions via the canonical inverse-image comparison. A single ambient class represents the comparisons on all traces simultaneously.
* **II.3.119**　射影極限と層コホモロジー・Mittag–Leffler 条件。Compute projective limits on sections, construct the comparison on cohomology and prove it is an isomorphism in degree zero. Solve the inhomogeneous difference equation using the eventual ranges of a translated tower. Deduce the vanishing of the actual first right derived limit under Mittag-Leffler. Prove cohomological dimension one, the Milnor exact sequence (88) for nonnegatively graded complexes of towers, and (89) for Čech cochains. Under assumptions A and B the canonical Čech map is an isomorphism. Transport it to the canonical sheaf comparison via II.3.79, in particular on a simultaneous Leray cover. For an integer-indexed bounded-below ML complex, the map from its termwise limit to the limit of a bounded-below injective replacement is a quasi-isomorphism. Prove (88) in integer degrees and (90) under assumption A alone. Identify its right-hand arrow with the actual comparison by checking its projections at every stage.
* **II.Ex.2**　環状域の正則指数列・接続射と巻数の負号。Identify the holomorphic derived boundary with the negative winding number via the exponential sequence. On every cover and subordinate subdivision the oriented crossing sum agrees with the evaluation. Identify the positive generator, evaluate an arbitrary based loop and deduce nonexistence of a global logarithm of the coordinate from the long exact sequence (Appendix pp.883–886, first solution).
* **II.Ex.3**　細分の単射性・全射性の反例・Leray 被覆。All five parts, including (v) in every degree by applying (iv) to the Leray isomorphism as in the Appendix.
