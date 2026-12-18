# 特異点集合、有限写像の次元と固有直像

ANNS v1.2 pp.429–431, 509。[利用例](../Examples/SingularAndFinite.lean) は `ANNS.ChapterIII.SingularAndFinite` を読み込む。以下の名前は特に断らない限り `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry` 内にある。

## III.2.52 と式 (163)

`theorem_2_52` は任意の複素空間について特異点集合の閉性と解析性を与える。被約なら正則部分が稠密になる。空間全体の純次元性は仮定しない。

- `Jacobian.formula_163` の入力は領域の定義イデアル J、その台の点 q、点の近くの有限個の切断 s と局所次元 d である。s の芽が q で J の茎全体を生成することを要求する。零点集合の一致だけでは、同じ集合に二重構造を入れた場合を区別できない。被約な解析的部分集合には III.2.163 による消滅イデアルを使える。
- `Jacobian.matrix` は §1 の正則ヤコビ行列を使う。各成分と偏微分の等式は `entry`、階数と核次元の和は `rank_add_nullity`。正則な場合には局所パラメータを持ち上げ、微分の積の公式を使って接空間に必要な次元を評価する。
- 逆向きでは `subsystem` で独立な方程式を取り、`Level.smooth` で滑らかな零点集合を作る。`Level.le` は座標に沿ったイデアルの生成を使う。`dimension_drop` は整域からの全射で核が非零なら Krull 次元が真に落ちることを使い、等次元ならもとの芽と一致することを示す。周囲と同次元の場合や次元零も含む。
- `Jacobian.component_criterion` は各既約成分上で成分の次元に応じた階数条件を与える。`SingularLocus.quotient` は局所有限な成分族と Oka の小行列式による解析性を組み合わせる。この方法では次元の異なる成分が交わっていてもよい。`SingularLocus.analytic` が局所モデルから大域化する。

`SingularLocus.decomposition` は本文の「被約化の特異点集合と冪零根基の台の和集合」を表す。`Reduction.topology` の逆像で台を揃える。`analytic_via_reduction` はこの分解による別の導出で、`analytic_nilSupport` では冪零根基の連接性と Oka の連接層の台の解析性を使う。`ThickModel` による共通の台上の被約化と局所冪零性は固有直像でも再利用する。

## III.2.53

`ANNS.ChapterIII.ComplexGeometry.Fermat.example_2_53` は射影平面内の X³ + Y³ + Z³ = 0 が一次元の複素部分多様体であり、対応する被約閉部分空間の特異点集合が空であることを示す。三つの座標の一つを 1 に正規化する各チャートで、式は x³ + y³ + 1 = 0、偏微分は 3x² と 3y² である。`partial_derivative`、`independent`、`frames` が微分計算から局所座標を与え、`manifold` が消滅イデアルによる構造層との同型を使う。

## III.2.169

`theorem_2_169` は固有正則写像 f と連接層 M に対し、II.3.99 の `Modules.direct (ThickModel.ringed f)` の右導来関手で記述した全次数の直像の連接性を与える。`coherent_direct` は次数零の自然同型を使った通常の直像の形である。

`ThickModel.reducedMap` で被約化上の射を構成し、`lift` で元の構造層上の射との可換性を確認する。局所モデル `atlas` と III.1.36 の連接性の比較により、Oka 0.64.0 から変更なく [0.640.0](OKA.ja.md) に収録された `Oka.Grauert.grauert` に直接渡せる。被約性や平坦性は仮定しない。文献 [Gr2] に対応する定理の証明は [Oka のソース](../Oka/GrauertTheorem.lean)に含まれている。

## III.2.54

`FiniteDimension.lemma_2_54` は dim X ≤ dim Y と全射の場合の等式を与える。本文の滑らかな層への分解と Sard の定理を経る証明に代えて、すでに Lean で証明された III.2.169 の次数零を使う。Oka 側の証明は ANNS に依存していない。

1. `finite_local` で各点の局所環の準同型が有限であることを示す。有限ファイバーの一つの点に指定した芽を直像の芽に延ばし、直像の連接性から得た有限生成系を制限する。
2. `local_dimension` で原像の局所次元を像の局所環を核で割った環の次元に移す。`pointwise` が各点での不等式を与える。
3. 全射なら `detect` により、ファイバー上のすべての核に入る芽は冪零である。ファイバーの有限性により各素イデアルは少なくとも一つの核を含む。式 (159) で最大次元の成分を選び、`maximum` で各像点の局所次元がファイバー上の局所次元の最大値であることを得る。

[公理・依存検査](../Verification/SingularAndFiniteAudit.lean) は、階数条件・冪零根基の台・各チャートの偏微分・固有直像・有限環準同型を経由することを確認する。ここで新しい公理や文献定理を仮定していない。
