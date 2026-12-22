# 第IV章　形式的自明性から正則な枠を得る

[English](FORMAL_PRINCIPLE.md) · [上田理論](UEDA.ja.md) · [楕円曲線上の直線束の場合](ELLIPTIC_LINE.ja.md) · [ANNS v1.2 本文656–657頁](https://tkoike.com/lecture/komaba2026/ANNS_v1_2.pdf#page=674)

## IV.6.15　強 1 凸複素多様体の場合

強 1 凸複素多様体 $X$ の例外集合を $C$ とし、$C$ の開近傍上の正則直線束を $M$ とします。$M$ が $C$ に沿って形式的に自明であれば、近傍を縮めると **$C$ 全体を含む近傍** 上で正則に自明になります。これが直線束の形式原理（FPLB）です。得られた正則な枠が、指定した形式枠を全次数で再現することまでは主張しません。

```lean
import ANNSUedaBridge.AdicFrameIndependence
import ANNSUedaBridge.FormalBundleIff

open ANNS.ChapterIV.JetTopology.FormalPrinciple

#check Bundle.theorem_6_15
#check Bundle.analytic_iff_formal
#check Bundle.isomorphic_iff_formal
#check Transition.theorem_6_15
#check Change.Model.proposition_2_23
#check remark_6_3
```

[可逆層を使う用例](../Examples/FormalLine.lean)は任意次元・任意余次元で使えます。Hausdorff かつ第二可算な空間上の複素座標系 `L`、強 1 凸性、`J.support = compactLocus L.object` を満たす定義イデアル `J` を用意します。`J` の連接性や `J` の定める構造の被約性は不要です。この台を含む開集合 `W` 上で直線束を構造層加群として与えます。

- [`Bundle.theorem_6_15`](../ANNSUedaBridge/FormalBundlePrinciple.lean) は、`W` 内のより小さい近傍と、そこに制限した層から単位加群への同型の存在を与えます。可逆層には逆向きも含む `Bundle.analytic_iff_formal` を使えます。
- [`Transition.theorem_6_15`](../ANNSUedaBridge/FormalPrincipleLine.lean) は遷移関数から出発します。形式枠は各 $n$ で $J^{n+1}$ を法とする局所的な単元を与えたものです。正則な局所代表の存在と、制限、枠の変更、低次への射影との両立性を要求します。
- [複素曲面で例外集合が被約曲線の場合](../Examples/RossiPrinciple.lean)は、曲面の座標系を使う `RossiTest.surface_6_15` を適用できます。特異点があっても、複数の成分があっても構いません。用例では、被覆を固定したときに式 (308) の Rossi の射で有限次数の情報からコホモロジー類を判定できることも扱います。

## IV.2.23、IV.6.1–5　選び方に依存しないもの

[IV.2.23](../ANNSUedaBridge/AdicSheafCanonical.lean) では、台が一致する二つの連接な定義イデアルについて、完備化した構造層の間に、周囲の構造層からの写像と可換な標準同型を構成します。特異点や非被約構造を許します。イデアルの冪の包含を局所的に両方向で得れば十分です。中心がコンパクトなら指数は一様に取れます。

[比較の用例](../Examples/AdicInvariance.lean)では複素多様体上で IV.6.1 の定義を使います。IV.6.2 では、同じ近傍上の二つの可逆層が形式的に同型なら、FPLB のもとで近傍を縮めると正則に同型になることを示します。IV.6.3 で扱うのは台を固定した連接イデアルの変更です。IV.6.4 の `Bundle.example_6_4` は多様体の一点の近傍での自明性を与えます。[同じ点での階乗級数](ADIC_GERMS.ja.md)は、指定した形式枠が正則な枠から来るとは限らないことを示します。

[IV.6.5 と式 (301)](../Examples/UedaComparison.lean) は中心上のユニタリ平坦な制限を使って上田の可逆層を構成します。条件と使い方は[正則関数の芽、形式単元、上田の可逆層](ADIC_GERMS.ja.md)を参照してください。

## IV.3.2–3、IV.3.7　有限次近傍への制限

ここではコンパクト Riemann 面 $Y$ 上のユニタリ平坦直線束 $F$ の零切断を扱います。コホモロジー次数 $q$ のとき、ファイバー方向の $n$ 次の係数は $H^q(Y,F^{-n})$ に属します。有限次近傍にはこれらの有限積、形式完備化には無限積が対応し、低次への制限は高次の係数を捨てる操作になります。

```lean
import ANNSUedaBridge.GlobalInfiniteOrder
import ANNSUedaBridge.TwistedTransitions

open ANNS.ChapterIV.JetTopology.LinearTube

#check FunctionsZero.proposition_3_2
#check FunctionsZero.proposition_3_3
#check FunctionsZero.constantsIso
#check LinearModel.proposition_3_2
#check LinearModel.proposition_3_7_criterion
```

- [次数0](../Examples/GlobalSections.lean)では平面座標による有限被覆の仮定は不要です。解析的な芽は係数で決まります。底空間が連結で $F$ が無限位数なら、零切断に沿う大域的な芽はすべて定数です。
- [次数1](../Examples/PowerClasses.lean)では平面座標による有限被覆を使います。有限次元性の判定には底空間の連結性と良被覆の仮定も使い、高次の係数群の消滅と[式 (289) の指数評価](FLAT_BOUNDS.ja.md)を合わせます。消滅だけでは不十分な例は [IV.3.4](JET_SERIES.ja.md) にあります。

この比較は上記の直線束で $q=0,1$ の場合を対象とします。任意の階数、一般の底空間や全コホモロジー次数への拡張は含みません。
