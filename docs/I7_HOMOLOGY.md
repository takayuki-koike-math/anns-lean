# Chapter I §7 の使い方

ANNS v1.2 の本文 pp.77–108 と Appendix pp.838–844 に対応します。v0.49.0 で §7 の全 37 項目に対応しました。36 項目が証明済みで、I.7.8 は記号の定義です。[§8 と章末問題](I8_GREENE_WU.md)も参照できます。

## 番号で探す

プロジェクト直下で次を実行すると、必要な import と代表的な宣言の #check が出ます。番号だけで検索すれば、仮定と残りの範囲、全宣言のソース位置も確認できます。

```sh
python3 scripts/lookup.py I.7.31 --lean
python3 scripts/lookup.py I.7.29
python3 scripts/lookup.py I.7.22 --lean
```

## 基本群とホモロジー

| ANNS | Lean での入口 | 使用例 |
| --- | --- | --- |
| I.7.12 | `ANNS.AlgebraicTopology.Hurewicz.abelianizationEquiv` は基点付き弧状連結空間の基本群の可換化を一次整数係数特異ホモロジーに同定します。写像の核、全射性、自然性も取り出せます。 | [HurewiczDegreeOne](../Examples/HurewiczDegreeOne.lean) |
| I.7.15 | `ANNS.CWGraph.example_7_15` は単純グラフの同型を CW 複体の同相写像に延長します。辺の端点は元の貼り付け写像から定義します。 | [SimpleCWGraphs](../Examples/SimpleCWGraphs.lean) |
| I.7.17–18 | `ANNS.Spheres.integral_formula` は n ≥ 1 の球面について次数 0 を含む全次数を扱います。Mayer–Vietoris と開被覆に対する小鎖の比較を用います。 | [SphereHomology](../Examples/SphereHomology.lean) と [InvarianceDimension](../Examples/InvarianceDimension.lean) |
| I.7.20, 24, 25 | `ANNS.SimplicialStars.Cells.Structure.lemma_7_20` の入力は局所有限な CW 複体の各閉胞体の単体座標と面上の整合性です。元の頂点を添字とする開星の有限交叉で、§8 の平坦係数の原始形式を `meeting_primitive` から得られます。 | [CellStars](../Examples/CellStars.lean) |
| I.7.22–23 | `ANNS.AlgebraicTopology.universal_coefficients` は整数係数特異鎖を用い、mathlib の導来関手 Ext から短完全列を構成します。係数拡大は純テンソルでの式と自然性を含みます。H² のねじれと H₁ のねじれの同型には H₁ の有限生成だけを使い、同型の標準性は主張しません。 | [UniversalCoefficients](../Examples/UniversalCoefficients.lean) |

## 平坦束とモノドロミー

`ANNS.CousinData` では、被覆の共通細分上で構造群が連続的に作用する束同型と、その作用が局所定数の平坦同型を区別します。I.7.26 では同型から遷移関数のゲージ変換則を導き、逆にゲージから全空間の同相写像を構成します。I.7.35 は階数 0 を含む一般線形群への特殊化です。[GaugeClassification](../Examples/GaugeClassification.lean)で両方向を確認できます。

* [FlatBundles](../Examples/FlatBundles.lean) では I.7.31 の同型判定と同型類の全単射を使用します。弧状連結性、局所弧状連結性、各点における単連結な開近傍の存在を使います。ファイバーへの連続な作用には忠実性で十分です。
* `Flat.PathAtlas.universal` が作る普遍被覆は基点付き道のモデルを持ちます。`deck_path` はループを道の前に付ける作用です。`quotientHomeomorph` は普遍被覆とファイバーの積を同値関係で割った商位相を比較します。積の順序を固定するために `Pi1` と `Loop` は互いに反対群です。
* [FlatCharacters](../Examples/FlatCharacters.lean) では可換構造群に対する I.7.32 と、I.7.36 の U(1) および ℂˣ に対する分類を使用します。離散群を係数とする一次特異コホモロジーの表示には I.7.12 と普遍係数定理を使います。
* [RotatingLines](../Examples/RotatingLines.lean) は I.7.29, 33 の同じ束を二つの位相で扱います。角度 θ は一周を 1 として測ります。離散化後に [0,z] を通る成分では z = 0 なら射影が同相です。非零なら有理角で回転の位数と同じ次数のべき乗被覆、無理角で実直線からの普遍被覆になります。通常の構造群付き束はすべて同型で、平坦同型の条件は角度の差が整数になることです。

## Appendix との対応

| 問題 | 解答開始頁 | 確認する箇所 |
| --- | ---: | --- |
| I.7.1 | 838 | [二円周の一点和](../Examples/NonabelianWedge.lean)の二つのループを被覆の非可換な置換で区別 |
| I.7.5 | 838 | [実数への持ち上げと巻き数](../ANNS/ChapterI/CircleWinding.lean) |
| I.7.13 | 839 | ホモトピー同値と特異ホモロジー |
| I.7.16 | 839 | [複素射影空間の偶数次元の胞体](../ANNS/ChapterI/ProjectiveCW.lean) |
| I.7.17–18 | 840 | 球面の二つの開集合と交叉、Mayer–Vietoris による次元降下、次元の位相不変性 |
| I.7.19 | 841 | 三角形に対する単体複体の具体例 |
| I.7.22 | 842 | 式 (20) と (23)、次数 0 の場合分け |
| I.7.23 | 843 | 式 (20) のねじれ部分と I.5.6 |
| I.7.26 | 843 | 共通細分を経たゲージ類と束の同型類の全単射 |
| I.7.30 | 844 | 区間の細分による平行移動とモノドロミー |

## 他節への補足

I.6.7 で引用される閉部分空間の反例は、有限離散 Fourier 変換のグラフを並べた複素 Banach 空間から構成しました。射影ノルムの下界が √n/2 まで増大するため、連続な線形射影は存在しません。[ClosedFourierGraph](../Examples/ClosedFourierGraph.lean)から利用できます。I.2.3, I.3.4, I.7.8 は記号と用語の対応として登録しました。`ANNS.Conventions.bracket` は ANNS の第一変数線形の約束を使います。

## I.7.7　トーラスと種数 g の曲面

本文 pp.80–81 と §8.4 pp.122–123 に対応します。[実行できる例](../Examples/SurfaceGroup.lean)には、次の使い分けを載せています。

| 手元のデータ | `ANNS.AlgebraicTopology` 以下の宣言 |
| --- | --- |
| n 次元トーラスの基点 1 | `torusDeckWinding`、`torusWindingIso`、`deckIso` |
| 閉円板を境界の同一視で割った空間 | `Cell.Surface.polygon_group` |
| Hausdorff 空間への連続全射とそのファイバー | `Cell.Surface.group_of_polygon` |
| モデルとホモトピー同値な空間と任意の基点 | `Cell.Surface.example_I_7_7` |
| 生成元の行き先と交換子の関係式 | `Cell.Surface.assignment` |

`Cell.Surface.Handle g` は `Fin g × Bool` です。各ハンドルについて α、β、α の逆向き、β の逆向きの順に辺をたどり、全部で 4g 辺を得ます。基点付きループは ANNS の経路の順で積を取ります。[群表示](../ANNS/ChapterI/SurfacePresentation.lean)の関係式はこの順序での交換子の積が 1 となる一個の式です。

[閉円板からの写像](../ANNS/ChapterI/SurfacePolygon.lean)について、内部の点が同一視されず、円周上の点だけが境界語の指定に従って同一視されることを `polygon_eq_iff` で証明しました。種数 0 では円周全体を一点につぶし、基本群は自明になります。[商の位相](../ANNS/ChapterI/SurfaceTopology.lean)についてコンパクト性と Hausdorff 性も証明済みです。証明は経路とホモトピーの細分を用いて、グラフに一つの 2 セルを貼る場合の van Kampen の計算を行います。

ここでいう種数は §8.4 の多角形による表示です。任意の閉向き付け可能曲面にこのような表示が存在するという曲面分類定理は、この計算の範囲外です。任意の空間への適用には上表の幾何学的データのいずれかを与えます。基本群の同型を仮定する箇所はありません。

## I.7.37　位相的複素線束の分類

本文 p.108 の標準的全単射を [LineChern](../Examples/LineChern.lean) で利用できます。`ANNS.LineClass.firstChern h` の引数は `h : ANNS.SimplicialStars.Triangulable X` です。これは局所有限な単体複体の実現との同相が存在するという [I.7.20 からの定義](../ANNS/ChapterI/TriangulatedGoodCover.lean)です。複体の有限性は不要です。

* 左辺は I.7.26 の同型類 `BundleClasses X ℂˣ ℂ`、右辺は通常の整数係数特異コホモロジー `SingularCohomology X ℤ 2` です。写像は Lean の `Equiv` で、逆向きには `.symm` を使えます。
* 各開星上での自明化を構成し、遷移関数を exp(2πi·) で持ち上げます。三重交差上での対数の Čech コバウンダリは整数値です。1 の分割による平均化で単射性と全射性を証明し、I.7.24 の比較で特異コホモロジーに移します。
* [具体的な計算式](../ANNS/ChapterI/LineClassification.lean)は `remark_I_7_37_apply` です。二つの分割から来る共通細分の交差が連結とは限らないため、そこでの局所定数の差を二重複体に移して比較します。[independent](../ANNS/ChapterI/LineCanonical.lean) は二つの分割から得た全単射が等しいことを示します。

この証明では、本文に別解として紹介された無限次元複素射影空間上の普遍線束や、多様体の三角形分割の存在定理を使いません。
