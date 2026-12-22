# III.2.55–57　解析的部分集合の三角形分割と勾配不等式

ANNS v1.2 pp.431–432 に対応します。III.2.55–56 は `import ANNS.ChapterIII.AnalyticNeighborhoodGlobal` で利用できます。従来の `ANNS.ChapterIII.RealAnalyticTools` にある引数付きの定理も使えます。
[利用例](../Examples/RealAnalyticTools.lean) と [依存関係の検査](../Verification/RealAnalyticToolsAudit.lean) も参照。

## 仮定の範囲

| 番号 | 構成と仮定 | 使い方 |
|---|---|---|
| III.2.55 | [`real_triangulation`](../ANNS/ChapterIII/WeierstrassGlobal.lean) が [Lo1, §3, Theorem 2, p.464] のうち実解析的方程式に使う部分を証明 | [`theorem_2_55_global`](../ANNS/ChapterIII/WeierstrassComplexGlobal.lean) で A とその上の有限個の解析的部分集合を同時に部分複体にする |
| III.2.56 | `remark_2_56` は与えられた分割からの帰結。純次元複素多様体の中では上の分割を利用 | [`analytic_pair_global` と `compact_homology_global`](../ANNS/ChapterIII/AnalyticNeighborhoodGlobal.lean) が強変形収縮近傍とホモロジーの結論を与える |
| III.2.57 と (164) | [一般の証明](GRADIENT_WITHOUT_RESOLUTION.ja.md) には外部入力なし | 以下の `Gradient` は [III.2.71 からの別導出](GRADIENT_RESOLUTION.ja.md)。入力不要の宣言は `GradientGraph.theorem_2_57` |

III.2.55 の周囲の純次元複素多様体は非コンパクトでも構いません。従来の `theorem_2_55`、`analytic_pair`、`compact_homology` の第1引数には `real_triangulation` を渡せます。

[曲線の場合](../Examples/CurveTriangulations.lean)には周囲に特異点を許す構成もあります。`import ANNS.ChapterIII.CurveNeighborhoods` を使います。コンパクト性・連結性・被約性の仮定は不要です。

* [`theorem_2_55_curves`](../ANNS/ChapterIII/CurveTriangulations.lean) は、周囲の複素空間 R の局所次元が各点で1以下なら、解析的部分集合 A と A 上の有限個の解析的部分集合に同時に適合する R の分割を与えます。
* [`remark_2_56_curves`](../ANNS/ChapterIII/CurveNeighborhoods.lean) は、周囲の次元を問わず A の局所次元が各点で1以下なら、A の分割と III.2.56 の全結論を与えます。各解析的部分集合 C について得るのは **C の A 内での近傍**です。A がコンパクトなら全次数で整係数特異ホモロジーが有限生成となります。

`import ANNS.ChapterIII.CurveProducts` では、局所次元1以下の複素空間の有限積に三角形分割を与えます。同じ曲線の有限直積では、座標どうしの一致と各座標が局所有限な解析的部分集合族のどの集合に属するかで決まる閉集合に同時に適合する分割を構成します。`theorem_2_55_curve_power` はこの範囲で周囲の積空間も含む III.2.55 を与えます。[積の用例](../Examples/CurveProducts.lean)には「少なくとも2成分が一致する」集合や、対角集合と座標条件の和があります。

`import ANNS.ChapterIII.SmoothNeighborhoods` を使う[滑らかな対の用例](../Examples/SmoothNeighborhoods.lean)もあります。A と C がともに滑らかでそれぞれ純次元なら `analytic_pair_smooth` が C の A 内での近傍を与えます。

**一般の有限生成**　`import ANNS.ChapterIII.CompactHomologyGeneral` で [`compact_homology_2_56`](../Examples/ExampleCompactHomology.lean) が使えます。任意の複素空間 R の任意のコンパクトな解析的部分集合 A に対して、各 H_q(A, ℤ) は有限生成です。III.2.57 を用いた勾配降下による局所レトラクションから局所可縮性を得て、Mayer–Vietoris 完全列により有限生成を導きます。局所可縮性はコンパクト性を使いません。ここで得た小さい近傍から大きい近傍への包含写像の可縮性と、同じ近傍内での強変形収縮やその近傍への平坦直線束の延長は区別が必要です。[定理別の案内](CHAPTER_III.ja.md#triangulations)を参照してください。

III.2.57 は [主化による別証明の入力](../Examples/LocalHypersurfaces.lean)も `GradientBridge.principal_resolution Marked.principalization_input n` で得られます。[Lo2] の勾配不等式を別に入力する必要はありません。`Gradient.noncritical` と `Gradient.small_dimension` は分解の入力を必要としません。後者では実次元 0 と 1 の場合に恒等写像を使い、1変数での零点の位数分解を mathlib から取ります。

## III.2.55 と III.2.56

`ComplexGeometry.AnalyticGeometry.theorem_2_55` の部分集合 `B j` は消滅イデアルで定める被約空間上の解析的部分集合である。周囲の複素多様体で解析的であること、正則な座標変換が実解析的であること、有限個の方程式を絶対値の二乗和一つで表せることを証明してから `real_triangulation` を使う。実解析的分割の証明では、コンパクトな部分ごとに閉半解析的集合の族に適合する分割を作り、境界で共通細分を取って貼り合わせる。空集合も扱える。

`Triangulations.Compatible` では元の位相を使い、mathlib の `CWComplex.Subcomplex` を X 上と A 上で作る。閉集合であることから面を含むことを導き、コンパクトなら選んだ胞体が有限個であることを示す。A に誘導された単体分割の座標は X の座標と一致する。B の強変形収縮近傍は A 内で指定された任意の近傍の内側に取れ、同じ近傍に II.3.117 の平坦直線束の延長が平坦同型を除いて一意に存在する。A がコンパクトな場合、有限良被覆からの Mayer–Vietoris 完全列で整係数特異ホモロジーの有限生成を全次数について示した。

## III.2.57

実解析的冪級数の各項を複素多重線形写像に延長し、次数 k のノルムの増加を nᵏ 倍に抑えて正の収束半径を得る。実切片への制限で関数と微分を比較し、複素線形微分のノルムを実微分の 2 倍以下で評価する。

`Gradient.PrincipalResolution` は零点の上での単項式表示、射影の固有性、零点集合の外での被覆を要求する。微分評価は含まない。単元と単項式の積で総次数を d とし、正の指数の座標で絶対値が最小のものを一つ選ぶ。座標の伸縮方向の微分と単元の下界から指数 1 − 1/(d+1) を得る。射影の連鎖律で元の微分に移し、コンパクトなファイバー上で有限個の評価をまとめ、閉写像性で近傍を縮める。

`Gradient.theorem_2_57` はユークリッド空間の式 (164)、`Gradient.formula_164` は有限次元実ノルム空間の形。`Gradient.holomorphic_squares` は正則関数の絶対値の二乗和に適用し、零点集合が特異であっても周囲の関数の勾配を評価する。
