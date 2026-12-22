# III.2.113・135　特異計量の大域正則化、Hörmander 評価と Nadel 消滅

```lean
import ANNS.ChapterIII.MetricSmoothApproximation
open ANNS.ChapterIII.MetricRegularization
#check estimate_187
#check nadel
#check global_approximation
```

[利用例](../Examples/MetricSmoothApproximation.lean)では、既に Borel 構造と σ コンパクト性を持つ場合の引数順も確認できます。名前が同じ既存定理との混同を避けるには `MetricRegularization.theorem_2_113` と `MetricRegularization.theorem_2_135` を指定してください。

## 原文と仮定

* ANNS v1.2 pp.464–468 の III.2.113 では、純次元 Kähler 多様体と滑らかな多重劣調和排出関数、正則直線束上の特異 Hermite 計量 s、連続な正の関数 ε、カレントの意味での曲率下限を仮定します。入力は可測な係数を持つ弱閉な (n,q) 形式です。式 (187) の前にある二つの可積分性、すなわち二乗ノルムについての通常の条件と 1/(q ε) 倍した条件を別々に受けます。Lean の q+1 が本文の q です。補助の滑らかな計量 h は係数空間の表示に用い、積分の重みは s です。
* `estimate_187` は排出関数から σ コンパクト性を導き、自然な Borel 構造を使い、可測な解、弱方程式、可積分性と式 (187) の不等式を返します。既存の `Solves187` の形では `theorem_2_113` が使えます。
* p.483 の III.2.135 は同じ下限から、乗数イデアルと K_X ⊗ L の正則切断の層のテンソル積について全正次数のコホモロジーが消えることを示します。`nadel` と `theorem_2_135` は II.3.61 の右導来で述べています。

## 正則化の証明と監査

第161–165分冊を採用しました。III.2.112 の局所畳み込みのずれを球上の最大値で評価し、滑らかな最大値で貼り合わせます。各座標域の端で四乗の補正を使います。ほとんど全ての点で、十分先の添字に寄与する補正は値も Levi 行列も零です。最小相対固有値によって測る曲率下限の不足分には連続な共通上界があり、ほとんど至る所で零に収束します。

* `global_approximation` は連続な ε ≥ 0 でも成立します。増大する滑らかな計量と曲率の誤差を構成する段階には Kähler 性も排出関数も使いません。
* `regularization_input` は [De1, Thm. 9.1, pp.504–505] のうち [III.2.113](SINGULAR_HORMANDER.ja.md) と [III.2.135](NADEL_VANISHING.ja.md) に必要な形を証明します。一般のカレント正則化に関する他の結論は対象外です。
* [依存監査](../Verification/MetricSmoothApproximationAudit.lean)で、大域正則化が上記の評価・消滅を前提にしていないことと、両定理が実際にこの正則化を経由することを確認します。[分冊の照合記録](OKA_CONNECTIONS.ja.md)も参照してください。
