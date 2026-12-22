# III.2.127–129　曲面・射影空間・Hopf 曲面

ANNS v1.2 p.477 の三例を `import ANNS.ChapterIII.HodgeExamples` で使えます。
[利用例](../Examples/HodgeExamples.lean) と [依存・公理の検査](../Verification/HodgeExamplesAudit.lean) を収録しています。
以下、Hodge 数は `ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge.DeRham`、射影空間と Hopf 曲面の位相は `ANNS.ChapterIII.ProjectiveTopology` を開いて使います。

## III.2.127　コンパクト Riemann 面

`example_2_127 a e` の `a` は曲線の任意の Hermitian 計量、`e` は第 I 章の種数 g の曲面模型へのホモトピー同値です。I §8.4 の種数の与え方を使います。向き付きの同相があれば、その同相から誘導されるホモトピー同値で十分です。

`surfacePeriods` は I.7.7 の曲面群表示と Hurewicz 写像から、通常の複素係数一次特異コホモロジーを 2g 個の生成元に沿う周期で線形に同定します。交換子がすべて消えるので周期は自由に指定できます。`genus_betti` が b₁、`surface_betti_two` が b₂ の計算です。b₀ は第 I 章の `singularCohomologyZeroComplexEquiv` によります。

Hodge 対称性と Kähler 性を組み合わせて h⁰⁰=h¹¹=1、h¹⁰=h⁰¹=g を得ます。`oneFormSections` は h¹⁰ を正則余接束の大域切断として読み替える同型です。

## III.2.128　複素射影空間

`example_2_128 n p q` は標準アトラスに対する全次数の Hodge 数を返します。`projective_betti` は 0 から 2n までの偶数次に限り 1 となる次元の式です。`projective_power` は該当する各次数で Fubini–Study 類の冪が非零になることを示し、`projective_plane` は本文の P² の図を与えます。

位相の計算には I.7.16 の複素射影空間と同じ超平面の列を使います。点を除いた開集合は超平面へ変形収縮し、アフィン開集合との交わりは奇数次元球面とホモトピー同値です。Mayer–Vietoris 完全列から `hyperplane_epi` を得て、複素係数の評価同型で双対化します。上端は Hodge の反転対称性から計算します。n=0 も同じ証明に含みます。

## III.2.129　対角収縮の一次 Hopf 曲面

`Hopf` 名前空間で実数 a に対し `ha : 0 < a` と `hb : a < 1` を与えます。`Space ha hb` は原点を除いた二次元複素 Euclid 空間の商です。`orbit_iff` は二点の像が一致する条件を整数冪の作用で記述します。`free`、`proper_action`、`shell` は自由性、固有不連続性、閉殻への代表の取り直しです。

`atlas` は対数半径が幅 1 の区間に入る開集合を使います。`change_lift` で局所切断の違いが一つの整数冪の作用になることを示し、複素線形な座標変換を得ます。`polarDiffeo` と `contraction` は極座標と高さの平行移動を、`diffeo` はこの複素座標系から誘導される実滑らか構造について S³×S¹ との微分同相を与えます。

`hopf_betti` は積の基本群から S³ の指標を消し、円周の巻き数で b₁=1 を導きます。`example_2_129` は同じ位相空間上の任意の純二次元アトラスと計量について Kähler 性を排除します。`Hopf.hopf_surface` で、構成したアトラスの複素多様体性、純次元、コンパクト性とこの結論をまとめて取り出せます。三例のための追加の外部入力はありません。
