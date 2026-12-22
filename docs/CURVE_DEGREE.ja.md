# III.2.141　コンパクト Riemann 面の次数と Pic⁰

ANNS v1.2, pp.487–488。[利用例](../Examples/CurveDegree.lean) では `import ANNS.ChapterIII.CurveDegree` を用います。以下の主な宣言は `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Picard.Curve` にあります。

## 射影直線

* `projectiveDegree : PicOne ≃+ ℤ` は III.2.25 の符号を使った次数同型です。`projective_positive` は超平面束の次数が 1、`projective_negative` は tautological 束の次数が −1 であることです。
* `proposition_2_141_projective` と `degree_iff` は任意の整数 m に対し、次数 m と tautological 束の −m 乗との同型が同値であることを与えます。`projective_sheaf` は正則切断の層を使う O(m) 版、`unique_twist` は唯一存在の形です。ここでは三角形分割の入力はありません。

## 一般の曲線でどのデータが要るか

* `c1_surjective` は III.2.116 と複体の次数から H²(O) = 0 を示し、(193) を使って得ます。三角形分割や向きは使いません。
* `T : ANNS.SimplicialStars.Triangulation X ι` とその頂点上の全順序、`o : ANNS.ChapterIII.SurfaceDegree.Orientation T.openStar` を与えます。四重交叉での頂点の重複、三角形があること、各面の符号 ±1、各辺での二面の符号付き入射の相殺、隣接三角形の連結性を課します。これらのデータを任意の曲線上で構成する段階は外部です。符号は選んだ向きに従い、原文の値には複素向きのデータを使います。
* `SurfaceDegree.Orientation.degreeEquiv` は I.7 の順序付き Čech 複体から H² ≃ ℤ を構成します。二次コサイクルの対角成分を一次コチェインの余境界で消し、昇順の面で類を判定します。各面の符号付き生成元が辺の余境界により一致し、全体の基本サイクルとの対で 1 に移ることから同型が従います。整数のままで進み、交代化のための階乗除算を使いません。
* `topDegree_eval` は特異コホモロジーと開星の比較を通じた面の総和です。`sheafDegree` が II.3.81 を介した層コホモロジー上の同型、`degree` が Pic 上の準同型です。`proposition_2_141` は全射性、`kernel` は核が Pic⁰ であることです。

## (196) と正種数

`period_natural` は係数を変えても基本類との対が可換であることです。`formula_196` は I.8.41 の意味で実 de Rham 類を基本類に対して評価し、III.2.22 から曲率の周期が整数次数と一致することを示します。`metric_independent`、`topological_iff`、`flat_iff_degree` はそれぞれ計量からの独立性、位相的な同型判定、ユニタリ平坦性の判定です。[因子の次数と Riemann–Roch](CURVE_RIEMANN_ROCH.ja.md) で、単純零点の指数が正になる向きを選び (197) と照合します。

`genus` は III.2.127 の曲面モデルを用い、Pic⁰ が複素次元 g、格子の階数 2g のコンパクト複素トーラスであることを示します。g > 0 のときは周期の半分から `two_torsion` で位数 2 の元を構成します。`distinct` は任意の整数次数で位相的に同型な相異なる正則同型類の存在です。`bijective_iff` は次数同型と種数ゼロとの同値です。
