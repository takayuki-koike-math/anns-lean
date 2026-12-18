# 零点定理から局所次元まで

ANNS v1.2 pp.420–423、507 に対応する。[利用例](../Examples/LocalGeometry.lean) は `ANNS.ChapterIII.LocalGeometry` を読み込む。以下は主に `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry` 内の宣言である。

## 被約化を定義する前に使う二つの定理

- III.2.37 の `theorem_2_37` は任意の複素空間の局所環で I(V(𝔞)) = √𝔞 を与える。`euclidean` は本文冒頭の ℂⁿ の場合。式 (157) の有限個の方程式版が `formula_157` で、代表を変えたときの一致が `independent` と `unique_zero_germ`。固定した Oka の `Oka.Nullstellensatz.radical_iff` に戻るため、切断と方程式を同じ座標近傍へ持ち上げる。
- `theorem_2_37_sheaf` はイデアル層の等式。`exponent_near` では各点ごとに近傍と正の冪指数を選べる。この形なら非コンパクトな開集合全体で一様な指数を要求しない。
- III.2.163 の `theorem_2_163` は、非被約の場合を含め、解析的部分集合の全消滅イデアル層が連接であることを示す。`common_generators` が p.421 の量化順序を表す。一つの近傍と有限個の切断を選んだ後に、その近傍の全点で茎を生成する。切断全体の加群の生成を主張するものではない。
- この証明は III.2.36 の商表示で局所方程式を同時に持ち上げ、周囲で `Oka.Grauert.Atlas.ideal_finite` を適用する。Oka 側では局所座標と `Oka.Second.okaII` を使う。続いて `map_closed`、`map_open` で有限生成性を戻し、構造層の連接性を使う。[依存検査](../Verification/LocalGeometryAudit.lean) は定理の型と証明から参照をたどり、被約化、式 (157)、局所分解、指定した Oka–Cartan の各定理が `theorem_2_163` の証明に現れないことを調べる。
- III.2.164 の `IdealComparison.image_analytic` と `shortExact` は、閉埋め込み j と定義イデアル J に対する 0 → J → I_{j(A)} → j_* I_A → 0 を扱う。`quotientIso` は周囲の構造層上の加群層同型。`inverseImage` はその商を引き戻した加法層の同型で、II.3.79 の `BaseMap.stalkUnit_germ` を使う。直後の一般の連接層に対する直像と式 (216) は別の主張である。

## 被約化と局所分枝

III.2.38 の `Reduction.object` は冪零元の層で割った空間。`topology` は閉部分空間の台から元の空間への同相、`localRing` は茎の商同型、`chart_comp` は根基による局所表示と元の空間への射の整合を与える。`universal` は被約空間からの一意分解、`onSpaces` は複素空間の圏の自己関手。解析的部分集合に標準被約構造を入れるときは `canonical` を使う。

III.2.39 の `Branches.duality` は解析的集合芽と根基イデアルの反順序同型。`irreducible_iff` が素性との同値、`domain_iff` が被約化の茎が整域になる条件である。`local_decomposition` が包含関係のある余分な成分を取り除いた有限集合の一意性、`local_branches` が極小素イデアルとの対応を与える。二重点は `Branches.double_point`、座標軸の交差は `NodeBranches.exact_branches` と `branches_card` を参照。

## 次元の規約

III.2.40 の `Dimension.localDim` と `dim` は `WithBot ℕ∞` に値を取る。空空間の次元は ⊥、局所次元は有限である。式 (159) の `formula_159` では I.5.19 の `ANNS.Codimension.quotient_dimension` と mathlib の極小素イデアルを使い、`component_max` で実際の局所分枝に適用する。

- `hol_dimension` は座標イデアルの真の素イデアル鎖で下界を、極大イデアルの座標生成と Krull の高さ定理で上界を与える。0 次元も含む。`smooth` はこれを複素多様体の座標次元と同定する。
- `least_equations` は指定した任意の開近傍の中で、点を孤立した共通零点にする関数の最小本数を与える。`zero_iff_isolated` で空の関数族を扱う。
- III.2.41 の `Dimension.Pure` は空間が非空であることも要求する。`remark_2_41` は多様体の `PureDim` との比較。`Dimension.Mixed.connected_example` では ℂ³ の平面と横切る直線の和に標準被約構造を入れる。全体は連結で次元 2、直線上の原点以外では局所次元 1、原点では 2 である。`Mixed.singular` はこの次元の変化から原点が特異点であることを導く。
