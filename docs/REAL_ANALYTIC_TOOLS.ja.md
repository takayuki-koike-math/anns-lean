# III.2.55–57　解析的部分集合の三角形分割と勾配不等式

ANNS v1.2 pp.431–432 に対応する。入口は `import ANNS.ChapterIII.RealAnalyticTools`。
[利用例](../Examples/RealAnalyticTools.lean) と [依存関係の検査](../Verification/RealAnalyticToolsAudit.lean) も参照。

## 仮定の範囲

| 番号 | 外部入力 | 使う箇所 |
|---|---|---|
| III.2.55 | `RealTriangulation`。本文 [Lo1, §3, Theorem 2, p.464] の実解析的方程式に関する部分 | `ambient_triangulation` で有限個の零点集合と両立する開単体を取る |
| III.2.56 | `remark_2_56` は与えられた分割のみ | `analytic_pair` と `compact_homology` は上の III.2.55 の入力から分割を作る |
| III.2.57 と (164) | [一般の証明](GRADIENT_WITHOUT_RESOLUTION.ja.md) には外部入力なし | 以下の `Gradient` は [III.2.71 からの別導出](GRADIENT_RESOLUTION.ja.md)。入力不要の宣言は `GradientGraph.theorem_2_57` |

III.2.55 は実解析的な三角形分割の存在を引数に取る。III.2.57 で局所主化を仮定するのは別導出に限る。[Lo2] の勾配不等式を別に入力する必要はない。`Gradient.noncritical` と `Gradient.small_dimension` は分解の入力を必要としない。後者では実次元 0 と 1 の場合に恒等写像を使い、1 変数での零点の位数分解を mathlib から取る。

## III.2.55 と III.2.56

`ComplexGeometry.AnalyticGeometry.theorem_2_55` の部分集合 `B j` は消滅イデアルで定める被約空間上の解析的部分集合である。周囲の複素多様体で解析的であること、正則な座標変換が実解析的であること、有限個の方程式を絶対値の二乗和一つで表せることを証明してから [Lo1] を使う。空集合も扱える。

`Triangulations.Compatible` では元の位相を使い、mathlib の `CWComplex.Subcomplex` を X 上と A 上で作る。閉集合であることから面を含むことを導き、コンパクトなら選んだ胞体が有限個であることを示す。A に誘導された単体分割の座標は X の座標と一致する。B の強変形収縮近傍は指定された任意の近傍の内側に取れ、II.3.117 の平坦直線束の一意性も従う。コンパクトな場合、有限良被覆からの Mayer–Vietoris 完全列で整係数特異ホモロジーの有限生成を全次数について示した。

## III.2.57

実解析的冪級数の各項を複素多重線形写像に延長し、次数 k のノルムの増加を nᵏ 倍に抑えて正の収束半径を得る。実切片への制限で関数と微分を比較し、複素線形微分のノルムを実微分の 2 倍以下で評価する。

`Gradient.PrincipalResolution` は零点の上での単項式表示、射影の固有性、零点集合の外での被覆を要求する。微分評価は含まない。単元と単項式の積で総次数を d とし、正の指数の座標で絶対値が最小のものを一つ選ぶ。座標の伸縮方向の微分と単元の下界から指数 1 − 1/(d+1) を得る。射影の連鎖律で元の微分に移し、コンパクトなファイバー上で有限個の評価をまとめ、閉写像性で近傍を縮める。

`Gradient.theorem_2_57` はユークリッド空間の式 (164)、`Gradient.formula_164` は有限次元実ノルム空間の形。`Gradient.holomorphic_squares` は正則関数の絶対値の二乗和に適用し、零点集合が特異であっても周囲の関数の勾配を評価する。
