# 追加仮定と形式化の範囲

[English and verification history](ASSUMPTIONS.md) · [第III章の案内](CHAPTER_III.ja.md) · [入力の一覧と出典](external-inputs.json)

**第III章 §2 の収録内容で、主要な結論の仮定として一覧の外部定理を要求する項目は0件です。** 番号付き209項目のうち、168件は形式証明を検査済み、39件は定義・記法、2件は原典参照です。[III.2.55 の三角形分割](#real-analytic-triangulation)に必要な実解析的三角形分割を構成しました。

**[III.2.72](#desingularization-tower) は任意の被約複素空間に使えます。** [順序付きの解消](RESOLUTION.ja.md)の仮定は `IsComplexSpace R` と `Reduced R` です。すべての被約複素空間について自然数順の塔が一つ取れるとする旧入力 `DesingularizationInput` は反証されました。特異集合の各連結成分がコンパクトな場合には、[自然数順の一つの塔](../Examples/LocalResolutionSeries.lean)も選べます。

集計は各番号の主な定理を対象にしています。定理の引数は `#print axioms` の出力に現れません。仮定と結論は `#check` で型を確認してください。形式化した命題と原文の数学的な対応は別途確認が必要です。

<a id="real-analytic-triangulation"></a>

## III.2.55–56　解析的部分集合に適合する三角形分割

**III.2.55**　従来の入力 [`RealTriangulation`](../ANNS/ChapterIII/AnalyticTriangulation.lean) は本文の [Lo1, §3, Theorem 2, p.464] のうち実解析的零点集合に使う部分です。この命題を [`real_triangulation`](../ANNS/ChapterIII/WeierstrassGlobal.lean) として証明しました。純次元複素多様体 R、解析的部分集合 A と A 上の有限個の解析的部分集合に同時に適合する三角形分割は [`theorem_2_55_global`](../ANNS/ChapterIII/WeierstrassComplexGlobal.lean) で得られます。R のコンパクト性は不要です。A がコンパクトなら、A への誘導分割は有限です。[`theorem_2_55_closed_space`](../ANNS/ChapterIII/WeierstrassClosedGlobal.lean) は、R の連接イデアルで定義された閉複素部分空間を周囲とする場合も扱います。

**III.2.56**　周囲が上記の複素多様体の場合、[`analytic_pair_global`](../ANNS/ChapterIII/AnalyticNeighborhoodGlobal.lean) によって、A 上の解析的部分集合 C に強変形収縮する **A 内の C の開近傍** が任意に小さく取れます。C 上の平坦直線束はその同じ近傍に平坦同型を除いて一意に延長できます。A がコンパクトなら、全次数での整係数特異ホモロジーの有限生成も `compact_homology_global` で得られます。

**旧版からの移行**　`theorem_2_55`、`analytic_pair`、`compact_homology` には、第1引数として `real_triangulation` を渡せます。[`remark_2_56`](../ANNS/ChapterIII/AnalyticNeighborhood.lean) は与えられた分割からの帰結です。

**周囲が任意の複素空間の場合**　[`compact_homology_2_56`](../ANNS/ChapterIII/CompactHomologyGeneral.lean) は、コンパクトな解析的部分集合について、全次数で整係数特異ホモロジーの有限生成を示します。三角形分割や次元・滑らかさの仮定は不要です。[局所可縮性](../Examples/ExampleCompactHomology.lean)にはコンパクト性も不要です。

次の[各場合](CHAPTER_III.ja.md#triangulations)には、それぞれ独立した構成もあります。

- 周囲の複素空間 R の局所次元が各点で1以下なら、[`theorem_2_55_curves`](../ANNS/ChapterIII/CurveTriangulations.lean) が解析的部分集合 A と A 上の有限族に同時に適合する R の分割を与えます。コンパクト性・被約性・連結性は不要です。
- A だけがこの次元条件を満たす場合にも、[`remark_2_56_curves`](../ANNS/ChapterIII/CurveNeighborhoods.lean) は A 自体の分割を与えます。A の各解析的部分集合 C に対し、**C の A 内での近傍**を任意に小さく取って C に強変形収縮でき、その同じ近傍に平坦直線束を平坦同型を除いて一意に延長できます。A がコンパクトなら整係数特異ホモロジーが全次数で有限生成です。高次元の周囲 R 全体の分割は含みません。
- [曲線の有限直積](../Examples/CurveProducts.lean)では、座標の一致と曲線上の局所有限な解析的部分集合族への所属で決まる閉集合について、周囲まで含めた同時分割が得られます。積の任意の解析的部分集合に対する主張は含みません。
- [複素アフィン配置と開配置空間](../Examples/AffineDomains.lean)では、複素アフィン部分空間の有限族を任意の開領域に制限した場合も扱います。曲線の有限直積では、置換群の作用で不変な開集合を用い、指定された条件を満たす集合族に適合する分割を得ます。
- ℂᵏ の任意の開集合で、有限個の複素多項式の共通零点集合と、さらに有限個の多項式系で切り出す部分集合を [`MixedPolynomialSystem.theorem_2_55`](../ANNS/ChapterIII/WeierstrassMixedSystem.lean) により同時に三角形分割できます。
- 任意次元で A と C がともに滑らかでそれぞれ純次元なら、[`analytic_pair_smooth`](../ANNS/ChapterIII/SmoothNeighborhoods.lean) が C の A 内での近傍について同じ結論を与えます。

<a id="local-principalization"></a>

## III.2.71 と式 (168)　連接イデアルの主化

[`Marked.theorem_2_71`](../ANNS/ChapterIII/MarkedLogResolution.lean) は、複素多様体の各連結成分で恒等的に零でない連接イデアルを、任意のコンパクト集合の近傍で主化します。滑らかな閉中心に沿う有限列を構成し、式 (168) の有効因子を重複度まで定めます。台がコンパクトなら `Marked.compact_support` を使えます。

従来の `PrincipalizationInput` を引数に取る定理には [`Marked.principalization_input`](../ANNS/ChapterIII/MarkedPrincipalizationInput.lean) を渡せます。III.2.57 と式 (164) の[主化を使う別証明](GRADIENT_RESOLUTION.ja.md)では、[用例](../Examples/LocalHypersurfaces.lean)のとおり `GradientBridge.principal_resolution Marked.principalization_input n` が任意次元で必要な入力を与えます。[主化を経由しない証明](GRADIENT_WITHOUT_RESOLUTION.ja.md)もあります。

<a id="desingularization-tower"></a>

## III.2.72　被約複素空間の特異点解消

[`Marked.Synchronization.theorem_2_72_ordered`](../ANNS/ChapterIII/SyncOrderedResolutionTheorem.lean) は非特異な空間からの一つの固有改変を与えます。正則部分上では同型で、特異集合の逆像に被約構造を入れると単純正規交差になります。各相対コンパクト開集合への制限は、大域的な順序を保ちながら滑らかな閉中心の有限回のブローアップに分解できます。特異集合がコンパクトなら空間全体で有限分解が得られます。[解消の案内](RESOLUTION.ja.md)には、非同型の段だけを残す方法と必要な `import` も載せています。

被約複素空間で**特異集合の各連結成分がコンパクト**なら、[`IdentityGluing.Neighbourhoods.resolve_compact_components`](../Examples/LocalResolutionSeries.lean) により、自然数順の一つの塔から非特異空間を始域とする固有改変を構成できます。正則部分上では同型で、特異集合の全逆像は単純正規交差です。特異集合全体のコンパクト性も、次元や各成分での解消の長さの一様な上限も要りません。相対コンパクト開集合上での有限分解には `desingularize_compact_components` を使います。

一方、[旧入力への反例となった被約曲面](../Examples/LocalResolutionDifference.lean)では、特異集合は連結かつ非コンパクトです。`LocalBlowups.strict_difference` は、相対コンパクト開集合上で有限分解をもつ一つの固有改変によってこの曲面を非特異化します。[`two_not_one` と `essential_limit`](../Examples/LocalResolutionSeries.lean) により、二つの塔を合成すれば非特異化でき、自然数順の一つの塔では足りず、最初の塔の極限段階が必要と分かります。

[`Marked.CompactPart.finite_near`](../Examples/CompactPartResolution.lean) は、被約複素空間の任意のコンパクト集合を一つの開近傍に収め、その上で有限対数的解消を構成します。空間もその特異集合もコンパクトとは限りません。[局所有限分解](../Examples/LocalResolutionFactors.lean)では、**同じ固有改変**を固定し、各相対コンパクト開集合への制限の有限分解を考えます。

[`LocalBlowups.Compatible.log_singular`](../Examples/LocalResolutionSNC.lean) による貼り合わせには **有向な開被覆と、そこで両立する最終射** が必要です。各開集合での有限解消の存在だけでは両立性は得られません。順序付きの解消定理は、互いに両立する制限を直接与えます。

[`Marked.Samuel.compact_singular_resolution`](../Examples/SamuelCompactResolution.lean) は特異集合がコンパクトな任意の被約複素空間の有限解消を構成します。正則部分の上で同型となり、特異集合の逆像は単純正規交差です。空間全体のコンパクト性は不要です。

[反例](../ANNS/ChapterIII/NaturalCounterexample.lean)は、どの被約複素空間でも全空間で一つの自然数列として解消塔を与えられるという旧入力 `DesingularizationInput` を反証します。原文が求めるのは各相対コンパクト開集合上で非自明な段が有限個になることです。

[依存検査](../Verification/NaturalInputAudit.lean)に現れる24宣言のうち、**21宣言は反証された前提を使う含意**であり、これらから幾何的結論は得られません。残る3宣言は旧入力の否定を結論とします。III.2.96・98・99・103・139・142・144 の推奨宣言は旧入力を使いません。[利用する定理の選び方](RESOLUTION.ja.md)、[該当宣言の一覧](NATURAL_TOWER_COUNTEREXAMPLE.ja.md)と [`refuted_inputs`](external-inputs.json) を参照してください。

- [`Marked.hypersurface_near_2_72`](../ANNS/ChapterIII/MarkedHypersurfaceDropResolution.lean) は、コンパクトな特異集合を含む一つの開近傍が複素多様体の超曲面として閉埋め込みできれば、解消の存在から与えます。
- [`locally_hypersurface_components`](../ANNS/ChapterIII/TowerLocallyHypersurface.lean) は、特異集合の各連結成分がコンパクトで各特異点の近くで超曲面表示をもつ場合を扱います。周囲の複素多様体は点ごとに選べ、特異集合全体のコンパクト性は不要です。
- [`mixed_components`](../ANNS/ChapterIII/TowerMixedComponents.lean) は、各特異点 x で、局所次元が1以下、局所正規交差、または「特異集合のうち x を含む連結成分がコンパクトで、かつ x の近くで超曲面表示をもつ」のいずれかを仮定します。初めの2条件は非コンパクトな成分上でも使えます。[`isolated_hypersurfaces`](../ANNS/ChapterIII/TowerMixedResolution.lean) は特異集合が離散で各特異点が局所的に超曲面の場合です。

[有限段階から解消を構成する判定条件](STATIONARY.ja.md)では、共通のブローアップ列を一つ用います。特異集合の各コンパクト部分の近傍で、ある有限段階までに単純正規交差となり、その後の中心がこの近傍の上に現れないことが必要です。有限段階はコンパクト部分ごとに選べます。この判定条件の適用には、条件を満たす列を個別に与える必要があります。

[`by_components`](../ANNS/ChapterIII/TowerComponentResolution.lean) は特異集合の各連結成分全体のある開近傍での解消に帰着します。[`connected_test`](../ANNS/ChapterIII/TowerConnectedTest.lean) は特異集合が空でなく連結な開部分空間に帰着します。特異集合が離散な場合の [`isolated_germs`](../ANNS/ChapterIII/TowerMixedResolution.lean) は、各特異点の近傍で滑らかな空間に至る有限列を仮定します。いずれも局所的な解消のデータを必要とする判定条件です。[用例](../Examples/LocalHypersurfaces.lean)も参照してください。

<a id="smooth-oriented-triangulation"></a>

## 交点数の式と部分形式化の範囲

- [式 (202)・(203)](INTEGRAL_INTERSECTION_NUMBERS.ja.md) で交点数とカップ積を比較する際に使う滑らかな向き付き分割は、純次元のコンパクト Hausdorff 複素多様体について構成済みです。`b : A.Pure n` から [`triangulable_of_pure b`](../ANNS/ChapterIII/CupTriangulable.lean) を作り、従来の `pairing` などに渡せます。III.2.55 の実解析的な零点集合への適合条件や、一般の滑らかな多様体の三角形分割とは適用範囲が異なります。[補足の式番号](CHAPTER_III_SUPPLEMENT.md)は番号付きの項目と別に集計します。 [分割に必要な条件と旧入力の記録](ASSUMPTIONS.md#smooth-oriented-triangulation)も参照してください。 同じ開被覆のもとですべての直線束の組に使える分割を得るには [`pairing_ordinary_cells`](../ANNS/ChapterIII/CupTriangulatedComparison.lean) を使えます。
- [III.3.11](CHAPTER_III.ja.md#herman-global) の局所 Brjuno 条件と大域 Herman 条件は、ともに必要十分条件です。対象は指定した回転数をもつ写像全体で、局所版では正の帯幅を固定し、回転に十分近い写像に限ります。
- ANNS 全体で部分形式化は24件です。各項目の収録範囲と仮定は[番号別索引](THEOREM_INDEX.md)から確認できます。 [余法層の冪](FORMAL_SPACES.ja.md#hypersurface-powers)は余次元 1 で、[指定した定義関数系の上田類](JETS_AND_AFFINE.ja.md#defining-functions)は曲面内の滑らかなコンパクト曲線で扱います。
- [III.3.6](CHAPTER_III.ja.md#circle-conjugacy) は、回転数が Diophantine 条件を満たし、向きを保つ実解析的な円周微分同相写像について、実解析的な共役の存在を示します。
- [III.3.18 と III.3.24](CHAPTER_III.ja.md#siegel-compacta) は許容領域と固定点での乗数を用います。実二次無理数の場合の境界接触は III.3.24 で示します。III.3.18 はこの結果を証明中で使い、任意の回転角について Siegel コンパクト集合を構成します。
- [III.3.23](CHAPTER_III.ja.md#exterior-convergence) では各コンパクト集合と、極限集合の穴を埋めた集合について、正規化した外部写像を与えます。(i) では全列と逆写像が無限遠を含めて収束します。(ii) は各集合を保つ正則写像の共通近傍での局所一様収束を仮定します。円周上の写像を与えれば、`lemma_3_23_ii` で単位円をまたぐ収束と回転数の収束が得られます。`common_annulus_exists` は円周上の写像も構成します。
- [III.3.27 と III.3.30](CHAPTER_III.ja.md#siegel-compacta) の対象は、回転角 $\theta$ が無理数のとき、III.3.18 の証明で構成した各 $K$ です。`DiscLimit f U θ K` は、角度とコンパクト集合の近似列が存在し、極限集合の穴を埋めると $K$ になることを表します。[式 (266)](../ANNSUedaBridge/PerezComparison266.lean) はこの構成から導きます。利用者が回転数の比較を仮定する必要はありません。
- III.3.27 は $K$ の周期点全体が $\{0\}$ であることを示します。III.3.30 は外部等角写像と、正規化円周測度に関してほとんど至る所で定まる境界値の代表を任意に選んで適用できます。[三つ目の用例](../Examples/PerezBoundaryDynamics.lean)では、許容領域、乗数の条件、$\theta$ の無理性を与えると、同じ $K$ に対する両方の結論が得られます。
- [III.3.12](CHAPTER_III.ja.md#brjuno-yoccoz) は、無理数 θ に対して [`remark_3_12_unconditional`](../ANNSUedaBridge/BrjunoYoccoz.lean) が Brjuno 条件の必要十分性を与えます。従来の [`remark_3_12`](../ANNSUedaBridge/QuadraticCriterion.lean) が仮定する `Quadratic.FiniteEstimate θ` は、新しい宣言の仮定にも証明にも使いません。
- [IV.2.7–9・11](FORMAL_SPACES.ja.md#formal-spaces) は各点で値が消える切断のなす内在的なイデアルを使います。IV.2.8 は空間と構造層に関する記法を収録しています。
- [IV.2.16](FORMAL_SPACES.ja.md#formal-modules) の定理 A・B は第0段が Stein であることを仮定します。[IV.2.18](FORMAL_SPACES.ja.md#completion) では複素空間上の連接イデアルに沿う完備化が形式複素空間になります。イデアルは根基イデアルでなくても構いません。[IV.2.19](FORMAL_SPACES.ja.md#coherent-completion) の完備化の完全性は連接加群を対象とします。
- [有限ジェットと茎](JET_LIMIT.ja.md)の IV.2.1 と IV.2.21 では周囲の空間とイデアルを固定します。モデルの射に対する関手性は[ジェットの解説](FORMAL_SPACES.ja.md#jets)にあります。IV.2.4 は有限次の肥厚の間の閉埋め込みを与えます。IV.2.20 では ℂ² 内の直線 `w = 0` から二つの環を計算し、原点で完備化層の茎から局所環の完備化への自然写像が単射で全射でないことを示します。中心の孤立点では同型です。
- IV.2.22 は部分形式化です。構造層の逆極限、茎をとる操作との非可換性、[発散する形式単元](ADIC_GERMS.ja.md)を扱い、指定イデアルで定めたジェットと内在的イデアルで定めたジェットの一般的な比較は残ります。[IV.2.25–26](FORMAL_SPACES.ja.md#jets) は指定イデアルと両立する射やモデルの変更を扱います。IV.2.24 では複素直線上の二つの指定イデアルを比較します。IV.6.4 は複素多様体の一点での局所自明性と発散する形式単元、IV.6.5 は上田の可逆層の定義を収録しています。中心への制限は自明で、その枠は別途選びます。
- [直線束の形式原理](FORMAL_PRINCIPLE.ja.md)では、IV.3.2–3・7 は次数0と1の係数表示、IV.6.2–4 は複素多様体での比較などの部分形式化です。IV.2.23 の完備化の比較と IV.6.15 の例外集合上の形式原理は、それぞれの仮定のもとで形式化しています。
- [IV.3.4 と式 (288)](JET_SERIES.ja.md)、[IV.3.5–6、IV.3.8–9 と式 (289)](FLAT_BOUNDS.ja.md)、[IV.6.14](ELLIPTIC_LINE.ja.md) は、平面座標による有限良被覆を備えたコンパクト連結 Riemann 面上のユニタリ平坦直線束の零切断を扱います。楕円曲線の場合の分類には標準束の自明性を使います。最良定数の増大度による形式原理の判定は任意の種数で使えます。これだけでは V.3.4 の一般の埋め込みに対する形式原理は得られません。
- [IV.6.6–8、IV.8.3、IV.8.5、IV.8.7、V.3.4](SUSPENSION.ja.md) と [IV.8.13](UEDA.ja.md) でも、次元や対象などを限定しています。V.3.4 で因子束の半正値性などから上田可逆層の形式的自明性を得た後、近傍での正則な自明性まで導く段階では直線束の形式原理を仮定します。
- [V.4.7・8](FORMAL_SPACES.ja.md#primitives) ではコンパクト Kähler 多様体を中心とし、平坦な枠を選びます。V.4.8 では適合座標、位数 $\mu$ の定義関数系、余境界が $k+1$ 次以上で消える正則 1 コチェインを与えます（$k\le\mu$）。中心上の多重調和な解は基本形では証明の中で構成し、定数項を指定する形では入力します。
- [IV.8.11](JETS_AND_AFFINE.ja.md#obstruction) では乗数が零でない正則な芽に対し、一次係数が 1 で第 $n-1$ 次まで共役を与えるジェットを固定します。次の係数の判定は共鳴する場合も含みます。全次数で非共鳴なら指定したジェットに一致する形式共役が一意に定まります。級数の収束は別途検証が必要です。
- [小池・上田の定理 V.4.10](JETS_AND_AFFINE.ja.md#affine) にはコンパクト連結 Kähler 多様体上の正則アフィン直線束の座標、付随直線束の整係数第一 Chern 類が捩れであること、正則切断がないことを与えます。[コンパクト化を構成する版](../ANNSUedaBridge/Koike410PCompactified.lean)は、これらの仮定からユニタリな枠、コンパクト化、無限遠でのノルムの局所表示（`InfinityCharts`）を導きます。別の埋め込みとノルムを指定する場合には、[その局所表示を与える版](../Examples/Koike410Scale.lean)が使えます。
