# III.2.189、190、197　稠密な Levi 葉と平坦直線束

ANNS v1.2 pp.529–530、541。入口は `import ANNS.ChapterIII.LeviFlatExamples`。
[利用例](../Examples/LeviFlatExamples.lean) と [依存検査](../Verification/LeviFlatExamplesAudit.lean)。

* 189 の `ComplexGeometry.LeviLeaf.constants_bijective` は非空コンパクトな滑らかな実超曲面を考える。葉の仮定 `DenseLeaf` は各点を通る実の連結積分多様体の像が稠密であること。Mini-Exercise III.2.10 の複素構造を使って葉上で最大値原理を適用し、超曲面上の一意性と連結性で大域化する。葉のパラメータ表示は単射を要求しない。
* 190 の `GrauertTorus` では四つの周期に関する座標で実四次元トーラスをとり、`fibers` で複素二次元空間からの射影のファイバーを確認した。`level_flat` は実超曲面の Levi 平坦性、`dense_leaf` は θ が無理数のときの稠密性。`weak_not_convex` は a < b ≤ a+1 の帯が弱 1 完備で正則凸でなく Stein でもないことを示す。正弦から作る排尽の二階微分、劣位集合のコンパクト性、正則切断の定数性を含む。幅が 1 未満の `one_sided` は境界で r < 0、補集合 (0,1) の `two_sided` は r ≠ 0 を与える。強 1 完備との比較に必要な後続の Stein 判定はこの例の検査から分離してある。
* 197 の `ComplexGeometry.AnalyticGeometry.FlatLine.lemma_2_197` は連結コンパクト被約複素空間で、III.2.58 の直線束と III.2.123 の構造から II.3.61 の H⁰ が有限次元、次元 0 または 1 かつ次元 1 と正則自明性が同値であることを示す。局所座標の絶対値だけで開始するときは `matrix_dimension`。III.2.91 と被約性により非零切断が至る所で消えず、直線束を自明化する。
* `character_formula` は III.2.130 の一意な H¹(X,U(1)ₓ) の類 c を取り、次元が `if c = 0 then 1 else 0` であることを返す。可逆層から直接使える。

受領した III.2.197 の局所枠表示を `FlatLineCriterionSections` で III.2.123 と、`FlatLineCharacter` で III.2.130 と接続した。新規外部入力なし。

## Oka 担当から受領した証明

次の識別子は接続用分冊の名前、右は受領時の SHA256SUMS の SHA-256。原本と各項目を照合した。Lean のビルドには下記の分冊を別途ダウンロードする必要はない。

* `concave-maximum`  `39543ca384b80a2f5531ad6249ee0b436579fb6775b8f62d1e5e4383293b5db6`
* `levi-leaf-constant`  `5f35217a67c9f2cb32fc9d49f82bb69e19662a936f595a187db6969410f9a046`
* `grauert-torus`  `076e09b0f9e266dd62e7f1ba04c35a08aa841c08ee8ec8932e9c9d1ff6c03c0b`
* `grauert-weak-complete`  `e430a4c83d92c47cb866b5f738c73b18da6660b7eb37601085450c708e6f053d`
* `grauert-levi-leaves`  `e8e39697055d8ebce7ad556679a0c959aecf99bb4446a0b2f52ad32d652151db`
* `flat-line-sections`  `3cec0aab2b64ea5073cbde42395fd6491a216cb7b8b1e14fd36aee4a243cf927`
