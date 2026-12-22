# III.2.136　小平の埋め込み定理と式 (191)

ANNS v1.2 pp.483–485 のうち、切断の補間に使う部分です。`ANNS.ChapterIII.KodairaInterpolation` を import し、`ANNS.ChapterIII.ComplexGeometry.KodairaEmbedding` を開きます。[利用例](../Examples/KodairaInterpolation.lean) で2点を分離する切断、指定した芽と同じ一次ジェットを持つ切断、逆標準束での Nadel 消滅の適用を検査します。

## 消滅からの補間

* `formula_191_pair` は相異なる2点での値の全射性です。各点で独立に局所枠を取れます。`formula_191_jet` は局所環を極大イデアルの2乗で割った環への全射性です。線束の局所枠で切断の芽の係数を読むので、値と微分を合わせた商になります。
* `interpolate_residues` は有限個の点に台を持つ任意のイデアル層に対して、各点の商への同時補間を与えます。イデアルをテンソルした層からの射が単射であることに局所自由性を使い、余核の切断を台の外でゼロとして貼り合わせ、II.3.61 の一次コホモロジーの消滅から持ち上げます。切断の環で先に商を取っても大域切断になるという仮定は使いません。

## 計量からの補間

`adjointIso` は逆標準束で捻った `adjointTwist b M` に最高次形式をテンソルしたものを M に戻します。III.2.135 の `theorem_2_135_monotone` を用いる `nadel_one` は、コンパクト Kähler 多様体上で滑らかな単調近似に共通の正の曲率下限があるときに補間に必要な消滅を導きます。この経路に [De1, Theorem 9.1] を別に与える必要はありません。

`Multiplier.chart_radial` と `chart_formula_190` は正の次元の中心付き座標で式 (189) と (190) を示します。`jet_of_poles` と `pair_of_poles` は補正項に局所対数表示があり、極の外で連続であるという条件を使います。この段階では計量と近似を引数としています。[一様補間](KODAIRA_UNIFORM_INTERPOLATION.ja.md) でこの計量と近似を構成し、零次元と可変次元を含めて式 (191) の全射性を示します。
