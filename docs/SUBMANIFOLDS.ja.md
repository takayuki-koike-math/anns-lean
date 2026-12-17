# 部分多様体の構造層

[第III章](CHAPTER_III.ja.md) · [番号別早見表](CHAPTER_III_LOOKUP.md) · [English guide](CHAPTER_III.md)

Definition III.2.7 と Mini-Exercise III.2.8 は pp.401–402、解答は Appendix p.898 にあります。名前空間は `ANNS.ChapterIII.ComplexGeometry` です。[最小例](../Examples/Submanifolds.lean) と [依存検査](../Verification/SubmanifoldsAudit.lean) を併せて利用できます。

## 式 (141) と部分空間のアトラス

`h : IsSubmanifold A S` は `IsClosed S` と各点における適合座標の存在です。部分空間は元の位相をもつ `↥S` です。`a : Slice.Frame A p m r` は中心 p、自由座標の数 m、方程式の数 r をもち、局所的な周囲の次元は m + r です。空集合、m = 0、r = 0 を除いていません。

- `a.formula_141` と `a.coord_inclusion` で添字の並び順と包含写像の表示を確認できます。
- `definition_2_7` は局所的な正則方程式の成分の微分の線形独立性を使った定義との同値です。微分が全射になることを双対基底で判定し、その核の座標を補って逆関数定理を適用します。
- `h.atlas` は部分多様体のアトラスです。`h.unique` が構成の選択によらないことを示し、`h.regular_iff` が部分多様体への写像の正則性を周囲の空間で判定します。
- 各次元を固定した場合の `h.smooth_embedding` と `h.analytic_embedding` は mathlib の `Manifold.IsSmoothEmbedding` です。固有性 `h.proper` には次元の固定は不要です。

## III.2.8(i)　連接性と生成元

`A.oka` は ANNS の構造層 `A.scalarSheaf` を Oka の `Stein.Functions` として扱います。`A.oka_embeddings` が局所表示を与え、`A.oka_atlas` が Stein 開集合の基底を与えます。ここで X 自身が Stein であることは使いません。

`A.vanish S` は Oka の消滅イデアル層です。`Atlas.mem_ideal` が切断の点ごとの消滅と所属の同値を与えます。`mini_exercise_2_8_i h` は、Oka の `Grauert.Atlas.ideal_finite` と III.2.5 を使い、III.1.43 と同じ部分層の議論で連接性を導きます。一般の解析的部分集合については `Atlas.analytic_iff_coherent` があります。

付録の生成元を指定したい場合は `a.spans` を使います。Oka の `Coordinate.kernel` が座標部分空間上で消える芽のイデアルを計算します。`Nullstellensatz.combination` の通常のイデアル所属と局所一次結合の同値により、`a.expand` で係数を共通の近傍上の切断として取り出せます。部分多様体の外では `Atlas.ideal_off` が全体との一致を与えます。

## III.2.8(ii)　逆像と制限の同型

`mini_exercise_2_8_ii h` は可換環の層の同型です。構成は次の順です。

1. `h.extension_iff` は部分多様体の正則関数の芽を、適合座標の後ろの変数に依存しないように延長します。`h.section_lift` は近傍を縮めた後の切断の持ち上げです。
2. `h.quotientPresheaf` は各 U に O_X(U) / I_Y(U) を割り当てます。`h.vanishing_ker` が分母と点ごとの消滅を照合します。これを層化した `h.quotient` が商層です。
3. `h.quotientIso` は商層を j_* O_Y と同一視します。`h.restrictionIso` が j⁻¹(O_X / I_Y) ≅ O_Y を与えます。II.3.93 の随伴に戻して元の制限写像になることを `h.restrictionIso_project` で確認します。この導出は第II章の `PullbackStalk.factor` と `PullbackStalk.unitPoint_iso` に依存します。
4. `h.mem_stalkIdeal` と `h.stalkQuotient` は茎での核と局所環の商です。`h.induced_ring` は Oka 側の誘導構造と各開集合上で関数の部分環が等しいことを示し、`h.inducedIso` はそれを層の同型にします。

各開集合上の制限が全射という仮定は使いません。これらの証明のための追加の外部仮定はありません。
