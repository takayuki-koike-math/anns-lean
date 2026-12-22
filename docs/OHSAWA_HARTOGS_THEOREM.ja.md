# III.2.192　大沢の Hartogs 型延長定理と境界の連結性

[利用例](../Examples/OhsawaHartogsTheorem.lean) ・ [依存関係と公理の検査](../Verification/OhsawaHartogsTheoremAudit.lean) ・ [境界評価と Mini-Exercise III.2.193](OHSAWA_HARTOGS_ESTIMATES.ja.md)

```lean
import ANNS.ChapterIII.OhsawaHartogsTheorem
open ANNS.ChapterIII.Ohsawa.Hartogs
#check theorem_2_192
#check vanishing_2_192
#check exercise_from_192
```

## 仮定と使い方

ANNS v1.2 pp. 531–537 に対応します。純次元 n ≥ 2 の Kähler 多様体上の連結開集合 Ω を考えます。閉包のコンパクト性と、領域の内外の向きを含む滑らかな境界の Levi 半正値性 `LeviBoundary`、一点での正の複素接方向 `PositivePoint` を仮定します。最後の仮定が境界の非空性も保証します。

* `(theorem_2_192 g kg h s c t p).1 K k i m f` は Ω ∖ K 上の正則関数 f に対し、制限値が一致する Ω 上の正則関数の存在と一意性を与えます。ここで k は K のコンパクト性、i は包含、m は `NoCompactComponent Ω K` です。各成分の閉包は **Ω の中で** 取ります。
* `(theorem_2_192 g kg h s c t p).2` は境界が連結であることを与えます。
* `vanishing_2_192` はコンパクト台付き Dolbeault 群 H_c^{0,1}(Ω) の消滅です。型に現れる Ω の σ コンパクト性には `atlas_sigma (Atlas.open_pure b Ω)` を使えます。

## 証明の流れ

1. `geometry` で完備 Kähler 計量と重みを用意します。III.2.193(ii) の最高次数の評価から `flat_inequality` を導き、Hodge 星を通して `weak_primitive` へ移します。
2. `minimal_solution` でコンパクト台をもつ滑らかな形式の対で近似し、`extend_solution` で周囲へ零延長します。`part_identity` と `Signed.exterior` から境界点の近くでの消滅を得ます。
3. `OutsideEquations.support` と `ExtendedField.compact_of_part` で原始関数の台を領域の内部に回収します。`compact_solve` と `extension_of_compact_primitives` を結んで結論を得ます。可解性や消滅を外部入力に加える必要はありません。

[Oka との対応](OKA_CONNECTIONS.ja.md) には第131分冊、旧第132–136分冊をまとめた第137分冊、第138分冊を登録しています。第137分冊で測度論の補題名を `propagate_ae` に統一し、第120分冊の `propagate` と区別しています。
