# III.2.64・67　有理型関数の層、主因子、Cartier 因子

ANNS v1.2 pp.436–438。入口は `import ANNS.ChapterIII.PrincipalDivisors`。
[利用例](../Examples/PrincipalDivisors.lean) と [依存検査](../Verification/PrincipalDivisorsAudit.lean) を参照。
以下では `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry` を省略する。

## 何を使うか

| 目的 | 名前 |
|---|---|
| 有理型関数、制限、正則関数の埋め込み | `Fractions.M R U`, `res`, `incl` |
| 構造層からの単射、正則性の各点判定 | `Fractions.incl_injective`, `holomorphic_iff`, `global_holomorphic` |
| 主因子と極の次数 | `Principal.divisorOn h f`, `divisor`, `Pole`, `quotient_pole` |
| 積・商・核・極の有無 | `Principal.divisorOn_mul`, `divisorOn_div`, `divisorOn_ker`, `divisorOn_effective` |
| 任意の局所商、枝への制限 | `Principal.quotient_around`, `divisorOn_quotient`, `exponent_pull`, `divisor_restrict` |
| 指定した Weil 因子の方程式 | `Principal.local_meromorphic`, `local_holomorphic`, `local_quotient`, `overlap_unit` |
| 被覆による Cartier 因子 | `Cartier.Divisor R`, `Defines`, `glue`, `definition_2_67`, `Effective` |
| Cartier 因子と Weil 因子の変換 | `Cartier.toWeil`, `ofWeil`, `weilEquiv`, `effective_compare` |

`Principal.divisor` は R 全体での写像。`divisorOn` の値域は `Weil.Divisor (R.restrict U)` である。`Principal.equation_iff` は `divisorOn h f = restrictTo h U L` を Cartier 因子の局所方程式の条件と同値にする。
群は Cartier 側を乗法、Weil 側を加法で書いた。`weilEquiv` では mathlib の `Multiplicative` が記法を合わせる。

## III.2.64　局所商からの構成

1. `Principal.zeros_hypersurface` は零集合の純余次元 1 を次元公式から得る。`NonvanishingGerms` は各点で芽が零元でない条件で、点で値 0 を取ってよい。`regular_section` が各連結成分上で恒等的に零でない条件と照合する。
2. `zeroDivisor` の係数は III.2.62 の `Along.exponent`。有限性を証明してから自然数・整数に移す。`amount_component` が非零項と零集合の既約成分を同定する。`global_prime` で各局所素因子がどの大域成分から来るかを一意に決める。
3. `dvd_iff` と `associated_iff` は芽ごとの整除、単元倍を因子の差の有効性、等号に変換する。`exponent_pull` が開埋め込みによる分裂後の重複度を保証する。`recover_signed` は局所有限な和から正負の積を作り、全成分で係数を復元する。
4. `Fractions.sheaf` は各点で `FractionRing (LocalRing R x)` に値を持つ局所分数を mathlib の `PrelocalPredicate.sheafify` で層化した可換環の層。分母に各茎での非零因子を要求する。整域性を要しない埋め込みがあり、`nilpotent_iff` が冪零性を反映する。`stalkEquiv` は多様体上で茎を実際の分数体と同定する。
5. `Fractions.local_reduced` は一意分解で約分し、既約性を近傍へ広げる。正則な局所方程式の族の互いに素な点は、二つの零因子が共通の成分を持たない点である。`Principal.coprime_open` が局所有限性からその開性を与える。

## III.2.67　局所単元倍と共通細分

`Cartier.sheaf` は各茎の全商環の単元を正則単元で割った群に値を持ち、局所的に有理型単元で表せるものの層。任意の開被覆での単元比条件から `glue` がただ一つの大域切断を作る。異なる被覆上の二組の方程式について、各共通部分での比が正則単元となることと切断の等号が同値となる。`Defines.overlap` はこの単元の一意性まで含む。

多様体では `Cartier.decompose` が各点で互いに素な分子・分母の二つの族を作る。各族の大域的な正則方程式は仮定しない。`Pair.compare` が、二組の比が同じ Cartier 因子を定めることと零因子の差の等号を同定する。`toWeil_ofWeil` と `ofWeil_toWeil` は両方の合成を検査する。

## 適用範囲と依存

一般の特異空間にも局所分数、正則単元による同値、有効性の定義が使える。Weil 因子との同型は複素多様体についての主張である。原文の [AS, Example 6.1] と [De4, Chapter II] に関する一般の特異空間の重複度の議論はこの同型に含まれない。

大域的既約成分には [III.2.45](GLOBAL_GEOMETRY.ja.md) を通じて `Oka.Grauert.AnalyticSets` と `Oka.Stein.IsStein.cartan` が使われる。分数の層化・正則性判定・共通細分の条件はこの結果に依存しない。新しい外部入力はない。
