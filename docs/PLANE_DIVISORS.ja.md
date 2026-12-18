# III.2.64　座標単項式とカスプの主因子

ANNS v1.2 p.436 の二例。入口は `import ANNS.ChapterIII.PlaneDivisors`。
[利用例](../Examples/PlaneDivisors.lean) で両方の式が確認できる。
[主因子の一般論](PRINCIPAL_DIVISORS.ja.md) の `Principal.divisor` を同じ複素平面に適用する。

## 座標軸

`PlaneCusp.divisor_axis` は各座標の主因子が座標軸一つで、その係数が 1 であることを示す。軸の既約性は座標を一つ消す正則写像の像として示し、原点で生成するイデアルが素という III.2.31 の結果を再利用する。

`divisor_monomial` は任意の自然数 a, b について div(zᵃwᵇ) = a{z=0} + b{w=0} を与える。本文の例は `example_2_64_monomial`。整数指数にも `divisor_laurent` を用意し、`laurent_pole` が負の指数と極の位数を結ぶ。

## 同じ正則関数に対する二つの次数

切断 `PlaneCusp.equation` は F = y² − x³ で、`curve` は C = {F = 0}。

- `order_origin` は F が極大イデアルの二乗に入り、縦軸への引き戻しが t² であることから点次数 2 を示す。
- `order_curve` は C に沿う次数 1 を示す。原点でも F の芽が素元なので、曲線に沿う既約因子は一回だけ現れる。
- `divisor_cusp` は大域的等式 div(F) = C を与える。C が正則パラメータ表示の像であることから既約性が平面全体で成立する。

本文で使う一変数の次数の矛盾は `no_root`。芽の既約性には固定版の `Oka.Cusp.no_regular_parameter` を使用した。F = ab が二つの非単元の積なら、一方 a の引き戻しは零である。a = cx + dy と書くと、縦軸での次数から d が単元と分かる。正規化 x = t², y = t³ で t = −c/d が正則な芽から得られて矛盾する。

一般補題 `Principal.zeroDivisor_single` は、零集合が既約なとき、一点での素元性から大域的係数が 1 と分かることを示す。主因子の一般構成には III.2.45 経由で `Oka.Stein.IsStein.cartan` を使う。二つの次数の計算にはこの入力は不要である。[依存検査](../Verification/PlaneDivisorsAudit.lean) も参照。新たな外部入力はない。
