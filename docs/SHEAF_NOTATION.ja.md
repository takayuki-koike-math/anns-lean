# III.2.18　多様体上の層と束

[第III章](CHAPTER_III.ja.md) · [番号別早見表](CHAPTER_III_LOOKUP.md) · [English guide](CHAPTER_III.md)

ANNS v1.2 pp.409–410。入口は [SheafNotation.lean](../ANNS/ChapterIII/SheafNotation.lean)。[利用例](../Examples/SheafNotation.lean) と [依存検査](../Verification/SheafNotationAudit.lean) はこのファイルを直接 import する。

名前空間は `ANNS.ChapterIII.ComplexGeometry`。以下で `A : Atlas X`、`U : Opens X`、`h : A.Pure n`、`E : HolBundle.Object A r` とする。

| 原文 | Lean の入口 | 対応 |
|---|---|---|
| Gₓ（局所定数層） | `constantIso X G` | II.3.54 の局所定数性と II.3 の `GX` を台となる集合値前層の自然同型で比較 |
| 𝒪ₓ と 𝒪ₓ* | `A.scalarSheaf`、`A.unitsEquiv U` | `Atlas.isUnit_iff` が単元と零点をもたない関数を両方向に結ぶ。単元群の加法表記は関数の積に対応 |
| 𝒪(E) | `E.sheaf` | III.2.12 の局所自由層。関数としての切断は `E.data.sectionsEquiv` |
| Ωᵖ、Ωᵖ(E) | `Tangent.scalarOmegaKernel h p`、`Tangent.omegaKernelIso h p E` | 複素ベクトル空間の層として ∂̄ の核。各開集合の切断は `scalarSections`、`omegaSections` |
| Aᵖ˒ᑫ、Aᵖ˒ᑫ(E) | `Tangent.scalarForms A p q`、`E.data.formSheaf p q` | III.2.17 の局所表示と貼り合わせ |
| Kᵖ˒ᑫ、Kᵖ˒ᑫ(E) | `Tangent.scalarCurrents h p q`、`Tangent.currents h p q E` | 下記の双対による構成 |
| 𝓘ₛ と 𝔪ₓ | `A.ideal S`、`A.pointIdeal x` | 関数の消滅条件。対応する加群層は `A.vanish S` |
| 𝒪(m) | `Tautological.O b m` | 同次座標の直線モデル。整数 m の符号は原文に従う |

## 点のイデアルの茎

`Atlas.pointIdeal_mem` と `pointIdeal_off` は開集合が点を含むかどうかで切断を記述する。`A.pointIdeal_stalk x` は局所環内のイデアルとしての等式。元の加群層の茎からは `A.maximalIdealEquiv x` を使い、切断の芽の像を `maximalIdealEquiv_germ` で計算できる。`idealStalkEquiv_smul` は係数環の同一視を明示したスカラー作用の公式。T₁ のもとで別の点の茎は全環となる。単集合が解析的であることを座標関数の差から導き、`point_coherent` は III.2.8 と Oka の `Grauert.Atlas.ideal_finite`、第一連接定理を利用する。

## カレントと捻り

純次元 n の Hausdorff・第二可算な場合、`Tangent.testFrames h p q E` は (n−p,n−q) 次・双対束値のテスト切断に用いる座標系。反正則側の共役ファイバー、テンソル積、滑らかな遷移を構成した。次数が範囲外なら `currents_outside` が零層を返す。範囲内では `currentIso` を経て `HolBundle.SmoothCoordinates.duality` がコンパクト台テスト切断の強双対への複素線形同型を与える。`current_eval` によって制限はテスト切断の零延長の双対に一致する。貼り合わせには I.8 の `ANNS.BundleCoverCurrents.exists_unique_gluing` と II.3.50 を適用。ここでの範囲は層の構成と制限で、III.1 の各座標分布との積分の規格化は含めていない。

`Tautological.twist b m` は同語反復束の −m 乗。`twist_nonneg`、`twist_nonpos`、`twistZero` が符号ごとの意味を固定する。`sheafSum`、`sheafDual`、`sheafMinusOne`、`sheafOne` は同型類の等式から同型を一つ選び、加群層のテンソル積・双対に移したもの。これらの選択に関する一意性や標準性は主張しない。
