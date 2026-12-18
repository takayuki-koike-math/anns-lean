# 有限分岐被覆と局所パラメータ表示

ANNS v1.2 pp.424–425。まず [利用例](../Examples/FiniteProjections.lean) のように `ANNS.ChapterIII.FiniteProjections` を読み込む。定理の入口は `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Euclidean.boxes`。結論を取り出す補題は主に `ANNS.ChapterIII.Parametrization` にある。

## III.2.42 と直前の定義

`ComplexGeometry.Atlas.Ramification` で有限写像、局所同型、不分岐被覆、枚数、分岐被覆を扱う。`UnramifiedOn.sheets` は各点の近傍で逆像を互いに交わらない開集合に分け、その上の写像と一致する双正則同型を与える。添字はその点のファイバーで、底の任意のより小さい開集合でも使える。

`Square.example_2_42` では実際の放物線 w² = z に大域座標 w を入れ、射影の中心ファイバー、原点での分岐、原点以外の二枚被覆、穴あき円板の逆像の連結性を証明する。冪写像には mathlib の `isCoveringMapOn_npow` を適用した。`Square.no_branch` は連続な一価の平方根を穴あき円板全体で選べないことを表す。

## III.2.43 と式 (160)

- `Euclidean.theorem_2_43` は III.2.39 の `Branches.Irreducible` と III.2.40 の `Dimension.ofGerm` を受け取る。`Euclidean.irreducible_iff` と `Euclidean.reducedRing` が Oka の周囲の関数芽と照合する。Oka の解析的集合、素イデアル、商環の次元から始める場合は `Parametrization.theorem_2_43` を使う。
- `Change n m` は ℂⁿ から ℂᵐ × ℂⁿ⁻ᵐ への可逆複素線型変換。`project L` は変換後の第一射影。`disc_iff` は上限ノルムの開球が多重円板であることを記す。`ArbitrarilySmall` は座標、例外関数、枚数を一度選んだ後、任意の近傍と正の上限に対して二つの半径を選べることを表す。本文の 1 ≤ m < n に加えて m = 0 と m = n も扱う。
- `P : Parametrized f A U d q` なら、`P.finite_map` が固有性、全射性、各ファイバーの有限性と上界 q、`P.central` が中心ファイバーの等式を与える。`P.analytic_exception` と `P.exceptional_ne` で底の真の解析的部分集合を得る。`P.source_complement` はその逆像を除いた集合を明示する。
- `P.connected`、`P.dense`、`P.unramified` が連結性、稠密性、純次元 m の埋め込まれた複素多様体と q 枚の不分岐被覆を与える。`P.local_sheets` で実際の双正則同型を取り出せる。`P.regular.unique` は周囲への包含が埋め込みになるアトラスの一意性。
- `Plane.plane_curve` は平面の既約な一関数芽と原点での消滅だけを仮定し、底の例外集合を原点に取る。III.1.33 と零点定理から素性を、単項イデアルによる商の次元から次元 1 を導き、一般次元と同じ構成を用いる。本文の例解にある Rouché による重複度込みの根数計算や判別式の具体式は使っていない。
- `avoid_germ` は指定した解析的集合が元の芽を含まなければ、正則な被覆部分がその集合を局所的に避けるように選べることを示す。`centered_ideal` と `centered_dimension` は平行移動用。

## 証明と依存先

本文の参照先は [De4] Chapter II, Theorem (4.19) と [No1] Theorems 6.4.14, 6.4.16。これらの主張を入力する箇所はない。[依存検査](../Verification/FiniteProjectionsAudit.lean) で以下の経路を確認できる。

1. 式 (160) の線型性を保持するため III.1.30 と III.1.29 から変数を一つ消去するたびに、Oka の `Small.rotate` と `Small.step` に線型射影を渡す。有限整拡大での次元比較には mathlib の going up を使う。
2. 固定版 Oka の `Dominant.primitive`、`PrimitiveModel.chart`、`Chart.dense` と正則陰関数定理から、例外集合外で局所グラフと稠密性を得る。有限写像の局所像の解析性から例外点を含めてファイバーの点数の下半連続性を示す。`stable_degree` により縮小しても枚数が一致する。
3. 底の例外集合の補集合には `Oka.Extension.riemann` を適用する。全空間の連結性は、仮に分離した場合の指示関数の分母を `Chart.clears` で払い、素性に反することから得る。最後に局所同相かつ閉写像でファイバーが有限なら被覆となる mathlib の定理を使い、シートと周囲の複素構造を照合する。
